module

public import BESPi8.OrbTrees.Orb95Top
public import BESPi8.OrbTrees.OrbMid
public import BESPi8.OrbTrees.OrbSmall

@[expose] public section

namespace BESPi8

set_option maxRecDepth 16384
set_option maxHeartbeats 0

def orbTreeOf (s : ℕ) : Option (BTree ℕ) :=
  match s with
  | 1 => some orbTree_1
  | 2 => some orbTree_2
  | 3 => some orbTree_3
  | 5 => some orbTree_5
  | 6 => some orbTree_6
  | 7 => some orbTree_7
  | 10 => some orbTree_10
  | 11 => some orbTree_11
  | 13 => some orbTree_13
  | 14 => some orbTree_14
  | 15 => some orbTree_15
  | 21 => some orbTree_21
  | 22 => some orbTree_22
  | 23 => some orbTree_23
  | 26 => some orbTree_26
  | 27 => some orbTree_27
  | 29 => some orbTree_29
  | 30 => some orbTree_30
  | 31 => some orbTree_31
  | 42 => some orbTree_42
  | 43 => some orbTree_43
  | 45 => some orbTree_45
  | 46 => some orbTree_46
  | 47 => some orbTree_47
  | 53 => some orbTree_53
  | 54 => some orbTree_54
  | 55 => some orbTree_55
  | 58 => some orbTree_58
  | 59 => some orbTree_59
  | 61 => some orbTree_61
  | 62 => some orbTree_62
  | 63 => some orbTree_63
  | 85 => some orbTree_85
  | 86 => some orbTree_86
  | 87 => some orbTree_87
  | 90 => some orbTree_90
  | 91 => some orbTree_91
  | 93 => some orbTree_93
  | 94 => some orbTree_94
  | 95 => some orbTree_95
  | _ => none

theorem orbTreeOf_valid (s : ℕ) (t : BTree ℕ) (h : orbTreeOf s = some t) :
    t.All (OrbRepValid s) := by
  unfold orbTreeOf at h
  split at h
  · cases h; exact orbTree_1_valid
  · cases h; exact orbTree_2_valid
  · cases h; exact orbTree_3_valid
  · cases h; exact orbTree_5_valid
  · cases h; exact orbTree_6_valid
  · cases h; exact orbTree_7_valid
  · cases h; exact orbTree_10_valid
  · cases h; exact orbTree_11_valid
  · cases h; exact orbTree_13_valid
  · cases h; exact orbTree_14_valid
  · cases h; exact orbTree_15_valid
  · cases h; exact orbTree_21_valid
  · cases h; exact orbTree_22_valid
  · cases h; exact orbTree_23_valid
  · cases h; exact orbTree_26_valid
  · cases h; exact orbTree_27_valid
  · cases h; exact orbTree_29_valid
  · cases h; exact orbTree_30_valid
  · cases h; exact orbTree_31_valid
  · cases h; exact orbTree_42_valid
  · cases h; exact orbTree_43_valid
  · cases h; exact orbTree_45_valid
  · cases h; exact orbTree_46_valid
  · cases h; exact orbTree_47_valid
  · cases h; exact orbTree_53_valid
  · cases h; exact orbTree_54_valid
  · cases h; exact orbTree_55_valid
  · cases h; exact orbTree_58_valid
  · cases h; exact orbTree_59_valid
  · cases h; exact orbTree_61_valid
  · cases h; exact orbTree_62_valid
  · cases h; exact orbTree_63_valid
  · cases h; exact orbTree_85_valid
  · cases h; exact orbTree_86_valid
  · cases h; exact orbTree_87_valid
  · cases h; exact orbTree_90_valid
  · cases h; exact orbTree_91_valid
  · cases h; exact orbTree_93_valid
  · cases h; exact orbTree_94_valid
  · cases h; exact orbTree_95_valid
  · cases h

end BESPi8
