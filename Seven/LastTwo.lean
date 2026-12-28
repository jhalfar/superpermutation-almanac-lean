import LowerBounds.J16Search
import LowerBounds.J16Tables

namespace SuperpermLowerBounds.Seven
open T5901J

def lastEight : Bool := J16.jSearch 7 DJ DRj [(1,0,0),(1,0,0),(1,0,0),(0,0,65)]
  ⟨[(J15.negInf,1000000000),(J15.negInf,1000000000),(J15.negInf,1000000000),
    (0,1000000000)],true,9,10,15,25,9⟩ 66 65 2 400 [] 0 1

def lastNine : Bool := J16.jSearch 7 DJ DRj [(1,0,0),(0,8,68),(0,8,68),(0,8,68),(0,8,68)]
  ⟨[(J15.negInf,1000000000),(0,1000000000),(0,1000000000),(0,1000000000),
    (0,1000000000)],true,9,10,15,25,9⟩ 64 68 4 400 [] 0 1

end SuperpermLowerBounds.Seven
