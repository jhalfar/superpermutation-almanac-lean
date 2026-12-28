import Seven.RidgeCrowd

namespace SuperpermLowerBounds.Seven.Paid

def ridge1 (l r : Nat) : Bool :=
  MeritJ16.RidgeCrowd.jSearch T5901.D16tab [] Pocket.specs Pocket.rules 50 84 1 256
    [(0,9,13),(0,15,7),(0,18,19)] true l r

def ridgeParent (l r : Nat) : Bool :=
  MeritJ16.RidgeCrowd.jSearch T5901.D16tab [] Pocket.specs Pocket.rules 50 84 1 256
    [(0,9,13),(0,15,7)] true l r

end SuperpermLowerBounds.Seven.Paid
