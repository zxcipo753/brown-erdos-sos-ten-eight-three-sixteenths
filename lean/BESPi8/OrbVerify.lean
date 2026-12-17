module

public import BESPi8.OrbShards.OrbShard01
public import BESPi8.OrbShards.OrbShard02
public import BESPi8.OrbShards.OrbShard03
public import BESPi8.OrbShards.OrbShard04
public import BESPi8.OrbShards.OrbShard05
public import BESPi8.OrbShards.OrbShard06
public import BESPi8.OrbShards.OrbShard07
public import BESPi8.OrbShards.OrbShard08
public import BESPi8.OrbShards.OrbShard09
public import BESPi8.OrbShards.OrbShard10
public import BESPi8.OrbShards.OrbShard11
public import BESPi8.OrbShards.OrbShard12
public import BESPi8.OrbShards.OrbShard13
public import BESPi8.OrbShards.OrbShard14
public import BESPi8.OrbShards.OrbShard15
public import BESPi8.OrbShards.OrbShard16
public import BESPi8.OrbShards.OrbShard17
public import BESPi8.OrbShards.OrbShard18
public import BESPi8.OrbShards.OrbShard19
public import BESPi8.OrbShards.OrbShard20

@[expose] public section

namespace BESPi8

set_option maxRecDepth 16384
set_option maxHeartbeats 0

theorem c1Tree_orb : c1Tree.All (fun c => rawOK (orderOfRow c) (rawEdges c) = true → OrbRowClosed c) :=
  ⟨⟨⟨⟨orb01_ok, orb02_ok⟩, ⟨orb03_ok, ⟨orb04_ok, orb05_ok⟩⟩⟩, ⟨⟨orb06_ok, orb07_ok⟩, ⟨orb08_ok, ⟨orb09_ok, orb10_ok⟩⟩⟩⟩, ⟨⟨⟨orb11_ok, orb12_ok⟩, ⟨orb13_ok, ⟨orb14_ok, orb15_ok⟩⟩⟩, ⟨⟨orb16_ok, orb17_ok⟩, ⟨orb18_ok, ⟨orb19_ok, orb20_ok⟩⟩⟩⟩⟩

theorem c1_orb_closed : ∀ c ∈ C1, OrbRowClosed c := fun c hc =>
  BTree.all_of_toList c1Tree_list c1Tree_orb c hc (c1_all_rawOK c hc)

end BESPi8
