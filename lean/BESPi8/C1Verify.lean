module

public import BESPi8.C1Shards.Shard01
public import BESPi8.C1Shards.Shard02
public import BESPi8.C1Shards.Shard03
public import BESPi8.C1Shards.Shard04
public import BESPi8.C1Shards.Shard05
public import BESPi8.C1Shards.Shard06
public import BESPi8.C1Shards.Shard07
public import BESPi8.C1Shards.Shard08
public import BESPi8.C1Shards.Shard09
public import BESPi8.C1Shards.Shard10
public import BESPi8.C1Shards.Shard11
public import BESPi8.C1Shards.Shard12
public import BESPi8.C1Shards.Shard13
public import BESPi8.C1Shards.Shard14
public import BESPi8.C1Shards.Shard15
public import BESPi8.C1Shards.Shard16
public import BESPi8.C1Shards.Shard17
public import BESPi8.C1Shards.Shard18
public import BESPi8.C1Shards.Shard19
public import BESPi8.C1Shards.Shard20

@[expose] public section

namespace BESPi8

set_option maxRecDepth 16384
set_option maxHeartbeats 0

def C1 : List ℕ :=
  shard01 ++ (
  shard02 ++ (
  shard03 ++ (
  shard04 ++ (
  shard05 ++ (
  shard06 ++ (
  shard07 ++ (
  shard08 ++ (
  shard09 ++ (
  shard10 ++ (
  shard11 ++ (
  shard12 ++ (
  shard13 ++ (
  shard14 ++ (
  shard15 ++ (
  shard16 ++ (
  shard17 ++ (
  shard18 ++ (
  shard19 ++ (
  shard20)))))))))))))))))))

theorem catalogue_size : C1.length = 5683 := by decide +kernel

-- Distinct residues imply distinct codes. No hashing assumption is used.
theorem catalogue_nodup : C1.Nodup := by
  have hs : (C1.map (fun x => x % 1000000007)).SortedLT := by decide +kernel
  exact List.Nodup.of_map (fun x => x % 1000000007) hs.pairwise.nodup

theorem catalogue_sound : ∀ c ∈ C1, BaseResult roots8 c :=
  all_append shard01_valid (
  all_append shard02_valid (
  all_append shard03_valid (
  all_append shard04_valid (
  all_append shard05_valid (
  all_append shard06_valid (
  all_append shard07_valid (
  all_append shard08_valid (
  all_append shard09_valid (
  all_append shard10_valid (
  all_append shard11_valid (
  all_append shard12_valid (
  all_append shard13_valid (
  all_append shard14_valid (
  all_append shard15_valid (
  all_append shard16_valid (
  all_append shard17_valid (
  all_append shard18_valid (
  all_append shard19_valid (shard20_valid)))))))))))))))))))

end BESPi8
