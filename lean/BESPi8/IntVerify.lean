module

public import BESPi8.IntShards.IntShard01
public import BESPi8.IntShards.IntShard02
public import BESPi8.IntShards.IntShard03
public import BESPi8.IntShards.IntShard04
public import BESPi8.IntShards.IntShard05
public import BESPi8.IntShards.IntShard06
public import BESPi8.IntShards.IntShard07
public import BESPi8.IntShards.IntShard08
public import BESPi8.IntShards.IntShard09
public import BESPi8.IntShards.IntShard10
public import BESPi8.IntShards.IntShard11
public import BESPi8.IntShards.IntShard12
public import BESPi8.IntShards.IntShard13
public import BESPi8.IntShards.IntShard14
public import BESPi8.IntShards.IntShard15
public import BESPi8.IntShards.IntShard16
public import BESPi8.IntShards.IntShard17
public import BESPi8.IntShards.IntShard18
public import BESPi8.IntShards.IntShard19
public import BESPi8.IntShards.IntShard20

@[expose] public section

namespace BESPi8

set_option maxRecDepth 16384
set_option maxHeartbeats 0

theorem c1Tree_internal : c1Tree.All (fun c => rawOK (orderOfRow c) (rawEdges c) = true → InternalClosed c) :=
  ⟨⟨⟨⟨int01_ok, int02_ok⟩, ⟨int03_ok, ⟨int04_ok, int05_ok⟩⟩⟩, ⟨⟨int06_ok, int07_ok⟩, ⟨int08_ok, ⟨int09_ok, int10_ok⟩⟩⟩⟩, ⟨⟨⟨int11_ok, int12_ok⟩, ⟨int13_ok, ⟨int14_ok, int15_ok⟩⟩⟩, ⟨⟨int16_ok, int17_ok⟩, ⟨int18_ok, ⟨int19_ok, int20_ok⟩⟩⟩⟩⟩

theorem c1_internal_closed : ∀ c ∈ C1, InternalClosed c := fun c hc =>
  BTree.all_of_toList c1Tree_list c1Tree_internal c hc (c1_all_rawOK c hc)

end BESPi8
