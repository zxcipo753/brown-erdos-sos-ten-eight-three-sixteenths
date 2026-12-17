module

public import BESPi8.OrbTrees.Orb95_0
public import BESPi8.OrbTrees.Orb95_1
public import BESPi8.OrbTrees.Orb95_2
public import BESPi8.OrbTrees.Orb95_3

@[expose] public section

namespace BESPi8

set_option maxRecDepth 16384
set_option maxHeartbeats 0

def orb_95_0_5511 : BTree ℕ := .node orb_95_0_2755 orb_95_2755_5511
def orb_95_5511_11022 : BTree ℕ := .node orb_95_5511_8266 orb_95_8266_11022
def orbTree_95 : BTree ℕ := .node orb_95_0_5511 orb_95_5511_11022
theorem orb_95_0_5511_valid : orb_95_0_5511.All (OrbRepValid 95) := ⟨orb_95_0_2755_valid, orb_95_2755_5511_valid⟩
theorem orb_95_5511_11022_valid : orb_95_5511_11022.All (OrbRepValid 95) := ⟨orb_95_5511_8266_valid, orb_95_8266_11022_valid⟩
theorem orbTree_95_valid : orbTree_95.All (OrbRepValid 95) := ⟨orb_95_0_5511_valid, orb_95_5511_11022_valid⟩

end BESPi8
