import Seven.ClaspCrowd

namespace SuperpermLowerBounds.Seven.Paid

def clasp1 (l r : Nat) : Bool :=
  MeritJ16.ClaspCrowd.jSearch T5901.D16tab [] Pocket.specs Pocket.rules 50 84 1 256
    [(0,9,13),(0,15,7),(0,18,19)] true l r

def claspParent (l r : Nat) : Bool :=
  MeritJ16.ClaspCrowd.jSearch T5901.D16tab [] Pocket.specs Pocket.rules 50 84 1 256
    [(0,9,13),(0,15,7)] true l r

end SuperpermLowerBounds.Seven.Paid
