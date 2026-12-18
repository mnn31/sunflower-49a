module

public import C49a.CheckBase
public import C49a.Check2

@[expose] public section

namespace C49aSunflower.Proof

theorem checkOrdered_shard4 : checkOrderedShard 4 = true := by decide +kernel

end C49aSunflower.Proof
