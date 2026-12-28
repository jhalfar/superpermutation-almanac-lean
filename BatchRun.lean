import Seven.Profile
import Fast7.Bulk
import Fast7.Tilt

/- The same arithmetic diagram and geometric tables are shared by all
   tasks in one batch. Only the marks and the interval vary by task.
   A batch may prove a proper subinterval of the refined residue list. -/
namespace SuperpermLowerBounds.Seven.Ports.Bulk
open Diagram Packed Hinge
open Braid (starts actions selectPlans)
open Flash (assemble)

@[noinline] def runBatch (code : Array Line) (fuel ds nt base stride first stop : Nat) : Bool :=
  let jl := PS.permCodes 7 7
  let keys := jl.toArray
  let ciT := PS.ciTab 7 jl
  let nxtT := PS.nxtTab 7 jl
  let s3T := PS.sdTab 7 3 jl
  let s4T := PS.sdTab 7 4 jl
  let ci := fun i : Nat => ciT[i]!
  let nxt := fun i : Nat => nxtT[i]!
  let key := fun i : Nat => keys[i]!
  let s3 := fun i : Nat => s3T[i]!
  let s4 := fun i : Nat => s4T[i]!
  let light := Flash.lookup jl.length (assemble ci nxt s3 (starts key nxt s4 0))
  let heavy := selectPlans jl.length (actions ci nxt key s3 s4)
  let start := jl.idxOf (PS.idcF 7)
  KS.par (fun j =>
    let k := base + stride * j
    unit ci nxt light heavy start code true jl.length fuel (fuel-ds) nt ⟨k,k+1⟩) first stop

def residueBatch (C : Scale) (caps : List (List Nat)) (s lo hi q cap fuel ds nt base stride first stop : Nat) : Bool :=
  let U := plan (book C 7 caps s lo hi)
  let G := Peak.precise U (s+1) (hi+1) 6 q cap
  if valid G U 6 then runBatch (Train.compile G.code) fuel ds nt base stride first stop else true

end SuperpermLowerBounds.Seven.Ports.Bulk
