module

public import C49a.CheckBase
public import C49a.Check3

@[expose] public section

namespace C49aSunflower.Proof

theorem checkOrdered_shard5 : checkOrderedShard 5 = true := by decide +kernel

end C49aSunflower.Proof
