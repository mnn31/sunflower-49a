module

public import C49a.CheckBase

@[expose] public section

namespace C49aSunflower.Proof

theorem checkOrdered_shard0 : checkOrderedShard 0 = true := by decide +kernel

end C49aSunflower.Proof
