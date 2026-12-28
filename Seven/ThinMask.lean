namespace SuperpermLowerBounds.Seven.Thin

@[inline] def filter (kind bits : UInt32) : UInt32 :=
  if kind == 0 then bits else bits &&& 47

end SuperpermLowerBounds.Seven.Thin
