module

public import C49a.CheckBase
public import C49a.Check0

@[expose] public section

namespace C49aSunflower.Proof

theorem checkOrdered_shard2 : checkOrderedShard 2 = true := by decide +kernel

end C49aSunflower.Proof
