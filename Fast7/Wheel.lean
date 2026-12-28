import Seven.Sound

/-! A five-class row with a light incident seam can be erased.
The proof of 'wheel' uses the chain argument of Jakub Halfar,
LowerBounds.K16Word, Apache 2.0. -/

namespace SuperpermLowerBounds.Seven.Ports

open PS (TRow IsSeq holesT linksT)
open S (PermW WLink DoorEq doorW)
open K16


theorem round_trip {w : List ℕ} (a : ℕ) (h : w.length = 6) :
    WLink 7 3 (w.rotate 4 ++ [a]) (w ++ [a]) := by
  change ((w.rotate 4 ++ [a]).rotate 6).drop 3 = (w ++ [a]).take 4
  rw [rot_last _ _ (by simpa using h)]
  simp only [List.drop_succ_cons]
  rw [List.rotate_eq_drop_append_take, List.drop_append_of_le_length
    (show 2 ≤ (w.drop 4).length by simp [h])]
  rw [List.drop_drop, List.drop_eq_nil_of_le (by omega), List.nil_append,
    List.take_append_of_le_length (show 4 ≤ w.length by omega)]
  omega

theorem wheel {Rb : List (List ℕ)} (hRb : Rb ≠ [])
    (hw : ∀ w ∈ Rb, PermW 7 w) (hdoors : List.IsChain (WLink 7 2) Rb)
    (hpw : List.Pairwise (fun a b => ¬ a ~r b) Rb) (hlen : Rb.length = 5) :
    WLink 7 3 (Rb.getLast hRb) (Rb.head hRb) := by
  have hD := S.door_chain (show 3 ≤ 7 by decide) Rb hw hdoors hpw
  obtain ⟨e, rest, rfl⟩ := List.exists_cons_of_ne_nil hRb
  have he := hw e List.mem_cons_self
  have hene : e ≠ [] := by
    intro h0
    have := he.2.1
    rw [h0] at this
    simp at this
  have hsplit := List.dropLast_append_getLast hene
  have hpl : e.dropLast.length = 7 - 1 := by rw [List.length_dropLast, he.2.1]
  have hD' : List.IsChain (DoorEq 7) ((e.dropLast ++ [e.getLast hene]) :: rest) := by
    rw [hsplit]
    exact hD
  have hl := chain_last (k:=7) (by omega) rest e.dropLast (e.getLast hene) hpl hD'
  have e1 : (e :: rest).getLast hRb
      = ((e.dropLast ++ [e.getLast hene]) :: rest).getLast (List.cons_ne_nil _ _) := by
    simp only [hsplit]
  have hr : rest.length = 4 := by simpa using hlen
  rw [e1, hl, hr]
  have hw' := round_trip (w:=e.dropLast) (e.getLast hene) hpl
  rw [hsplit] at hw'
  exact hw'


abbrev seam (x y : TRow) :=
  ∀ (hx : x.2 ≠ []) (hy : y.2 ≠ []), PS.LinkK 7 y.1 (x.2.getLast hx) (y.2.head hy)

theorem skip_light {u b c v : List ℕ} {e : ℕ} (left : WLink 7 3 u b)
    (mid : WLink 7 3 c b) (right : PS.LinkK 7 e c v) : PS.LinkK 7 e u v := by
  constructor
  · intro a
    exact left.trans (mid.symm.trans (right.1 a))
  intro a
  change (u.rotate 6).drop 4 = v.take 3
  have t := congrArg (List.drop 1) (left.trans mid.symm)
  simp only [List.drop_drop] at t
  exact t.trans (right.2 a)

theorem skip_right {u b c v : List ℕ} {e : ℕ} (left : PS.LinkK 7 e u b)
    (mid : WLink 7 3 c b) (right : WLink 7 3 c v) : PS.LinkK 7 e u v := by
  constructor
  · intro a
    exact (left.1 a).trans (mid.symm.trans right)
  intro a
  have t := congrArg (List.take 3) (mid.symm.trans right)
  simp only [show 7 - 3 = 4 by decide, List.take_take, show min 3 4 = 3 by decide] at t
  exact (left.2 a).trans t

theorem in_wheel {L : List TRow} (h : IsSeq 7 L) {x : TRow} (hx : x ∈ L)
    (len : x.2.length = 5) (ne : x.2 ≠ []) : WLink 7 3 (x.2.getLast ne) (x.2.head ne) := by
  apply wheel ne (h.words x hx) (h.doors x hx) _ len
  have sm : List.Sublist [x] L := by simpa using hx
  have p := h.classes.sublist (List.Sublist.flatten (sm.map Prod.snd))
  simpa using p

theorem inner_seam {L : List TRow} (h : IsSeq 7 L) {u x y : TRow} (hx : x ∈ L)
    (len : x.2.length = 5) (p : seam u x) (q : seam x y)
    (light : x.1 = 0 ∨ y.1 = 0) : seam u (x.1 + y.1, y.2) := by
  intro hu hy
  have hn := h.pieces_ne _ hx
  have loop := in_wheel h hx len hn
  change PS.LinkK 7 (x.1 + y.1) _ _
  rcases light with a | b
  · rw [a,zero_add]
    exact skip_light ((p hu hn).1 a) loop (q hn hy)
  rw [b,add_zero]
  exact skip_right (p hu hn) loop ((q hn hy).1 b)


def join (x y : TRow) : TRow := (x.1+y.1,y.2)

theorem chain_skip {U V : List TRow} {x y : TRow} (h : IsSeq 7 (U ++ x :: y :: V))
    (len : x.2.length = 5) (light : x.1 = 0 ∨ y.1 = 0) :
    List.IsChain seam (U ++ join x y :: V) := by
  have hc : List.IsChain seam (U ++ x :: y :: V) := h.links
  rw [List.isChain_append, List.isChain_cons_cons] at hc
  rw [List.isChain_append]
  refine ⟨hc.1, ?_, ?_⟩
  · rw [List.isChain_cons]
    have h' := List.isChain_cons.mp hc.2.1.2
    exact ⟨fun z hz => h'.1 z hz,h'.2⟩
  intro u hu v hv
  simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hv
  subst v
  exact inner_seam h (by simp) len (hc.2.2 u hu x rfl) hc.2.1.1 light


theorem skip {U V : List TRow} {x y : TRow} (h : IsSeq 7 (U ++ x :: y :: V))
    (len : x.2.length = 5) (light : x.1 = 0 ∨ y.1 = 0) : IsSeq 7 (U ++ join x y :: V) := by
  have sm : List.Sublist ((U ++ join x y :: V).map Prod.snd)
      ((U ++ x :: y :: V).map Prod.snd) := by
    simp only [List.map_append, List.map_cons]
    exact List.Sublist.append (List.Sublist.refl _) (List.Sublist.cons _ (List.Sublist.refl _))
  have lift : ∀ t ∈ U ++ join x y :: V, ∃ z ∈ U ++ x :: y :: V, t.2 = z.2 := by
    intro t ht
    obtain ⟨z,hz,a⟩ := List.mem_map.mp (sm.subset (List.mem_map_of_mem (f:=Prod.snd) ht))
    exact ⟨z,hz,a.symm⟩
  refine ⟨?_,?_,?_,?_,chain_skip h len light,h.classes.sublist (List.Sublist.flatten sm)⟩
  · intro t ht
    obtain ⟨z,hz,a⟩ := lift t ht
    rw [a]
    exact h.words z hz
  · intro t ht
    obtain ⟨z,hz,a⟩ := lift t ht
    rw [a]
    exact h.pieces_ne z hz
  · intro t ht
    obtain ⟨z,hz,a⟩ := lift t ht
    rw [a]
    exact h.size_le z hz
  intro t ht
  obtain ⟨z,hz,a⟩ := lift t ht
  rw [a]
  exact h.doors z hz


def Rigid (L : List TRow) : Prop :=
  ∀ M : List TRow, IsSeq 7 M → (∀ t ∈ M, t.1 ≤ 1) → M.length + 1 = L.length →
    holesT 7 M + 1 = holesT 7 L → linksT M ≤ linksT L → linksT L ≤ linksT M + 1 → False

def Tight (L : List TRow) : Prop :=
  ∀ U x V, L = U ++ x :: V → x.2.length = 5 →
    U ≠ [] ∧ x.1 = 1 ∧ ∃ y W, V = y :: W ∧ y.1 = 1

theorem skip_count {U V : List TRow} {x y : TRow} (ne : U ≠ [])
    (light : x.1 = 0 ∨ y.1 = 0) :
    linksT (U ++ join x y :: V) = linksT (U ++ x :: y :: V) := by
  obtain ⟨z,W,rfl⟩ := List.exists_cons_of_ne_nil ne
  rcases light with a | b
  · simp [linksT,join,List.countP_cons,a]
  simp [linksT,join,List.countP_cons,b]


theorem first_ne {x : TRow} {V : List TRow} (h : IsSeq 7 (x :: V))
    (tag : ∀ t ∈ x :: V, t.1 ≤ 1) (r : Rigid (x :: V)) (len : x.2.length = 5) : False := by
  apply r V (h.infix ⟨[x],[],by simp⟩) (fun t ht => tag t (by simp [ht])) rfl
  · simp [PS.holesT_cons,len,Nat.add_comm]
  · cases V
    · simp [linksT]
    simp only [linksT,List.tail_cons,List.countP_cons]
    omega
  cases V
  · simp [linksT]
  simp only [linksT,List.tail_cons,List.countP_cons]
  split <;> omega

theorem last_ne {x : TRow} {U : List TRow} (h : IsSeq 7 (U ++ [x]))
    (tag : ∀ t ∈ U ++ [x], t.1 ≤ 1) (r : Rigid (U ++ [x])) (len : x.2.length = 5) : False := by
  apply r U (h.infix ⟨[],[x],by simp⟩) (fun t ht => tag t (by simp [ht]))
  · simp
  · simp [len,PS.holesT]
  · cases U
    · simp [linksT]
    simp [linksT,List.countP_cons]
  cases U
  · simp [linksT]
  simp only [linksT,List.cons_append,List.tail_cons,List.countP_append,List.countP_cons,List.countP_nil]
  split <;> omega

theorem tight_of_rigid {L : List TRow} (h : IsSeq 7 L) (tag : ∀ t ∈ L, t.1 ≤ 1) (r : Rigid L) :
    Tight L := by
  intro U x V e len
  subst L
  have ne : U ≠ [] := by
    intro en
    subst U
    exact first_ne h tag r len
  cases V
  · exact (last_ne h tag r len).elim
  rename_i y W
  have tx := tag x (by simp)
  have ty := tag y (by simp)
  have both : x.1 = 1 ∧ y.1 = 1 := by
    by_contra hb
    have light : x.1 = 0 ∨ y.1 = 0 := by omega
    have links := skip_count (V:=W) ne light
    apply r _ (skip h len light)
    · intro t ht
      rcases List.mem_append.mp ht with a | b
      · exact tag t (by simp [a])
      rcases List.mem_cons.mp b with rfl | b
      · change x.1 + y.1 ≤ 1
        omega
      exact tag t (by simp [b])
    · simp [Nat.add_assoc]
    · simp only [PS.holesT_append,PS.holesT_cons,join,len]
      omega
    · exact links.le
    omega
  exact ⟨ne,both.1,y,W,rfl,both.2⟩

def Slope (P : ℕ → ℕ → ℕ) (s lo hi : ℕ) : Prop :=
  ∀ d : ℕ, lo ≤ d + 1 → d + 1 ≤ hi → P s d < P s (d + 1) ∧ P (s-1) d < P s (d + 1)

theorem rigidity {P : ℕ → ℕ → ℕ} {s lo hi : ℕ} (h : Slope P s lo hi)
    (low : ∀ j, j < s → PS.SeqCapLt 7 j (P j) (hi + 1))
    {n : ℕ}
    (ih : ∀ m : ℕ, m < n → ∀ M : List TRow, M.length = m → IsSeq 7 M →
      (∀ x ∈ M, x.1 ≤ 1) → linksT M = s → holesT 7 M < hi + 1 → M.length ≤ P s (holesT 7 M))
    {L : List TRow} (len : L.length = n) (links : linksT L = s)
    (l : lo ≤ holesT 7 L) (u : holesT 7 L ≤ hi) (bad : P s (holesT 7 L) < L.length) :
    Rigid L := by
  intro M hM tags lM dM eM uM
  have b := h (holesT 7 M) (by omega) (by omega)
  rw [dM] at b
  by_cases a : linksT M = s
  · have c := ih M.length (by omega) M rfl hM tags a (by omega)
    omega
  have c := low (s-1) (by omega) M hM tags (by omega) (by omega)
  omega

def After : ℕ → List TRow → Prop
  | _, [] => True
  | prev, x :: V =>
    (prev = 1 → x.1 = 1) ∧ (x.2.length = 5 → x.1 = 1) ∧ After (6-x.2.length) V

theorem tight_tail {U : List TRow} {x : TRow} {V : List TRow} (h : Tight (U ++ x :: V)) :
    After (6-x.2.length) V := by
  induction V generalizing U x
  · trivial
  rename_i y W ih
  refine ⟨?_,?_,?_⟩
  · intro a
    obtain ⟨_,_,z,T,e,t⟩ := h U x (y::W) rfl (by omega)
    rw [List.cons.inj e |>.1]
    exact t
  · intro b
    exact (h (U++[x]) y W (by simp) b).2.1
  apply ih (U:=U++[x]) (x:=y)
  simpa using h

theorem after_relab (v : List ℕ) {h : ℕ} {W : List TRow} (p : After h W) :
    After h (PS.relabSeq v W) := by
  induction W generalizing h
  · trivial
  rename_i y W ih
  simp only [PS.relabSeq,List.map_cons,After,List.length_map] at p ⊢
  exact ⟨p.1,p.2.1,ih p.2.2⟩

end SuperpermLowerBounds.Seven.Ports
