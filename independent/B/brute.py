"""Naive reference: P(F) <=> for ALL ordered triples (A,B,C) in F (repetition allowed),
A&B == A&C == B&C implies A == B == C. Also duplicates in the list violate (F must be a set)."""
import sys
def P(L):
    if len(set(L)) != len(L): return False
    for A in L:
        for B in L:
            ab = A & B
            for C in L:
                if (A & C) == ab and (B & C) == ab and not (A == B == C):
                    return False
    return True
if __name__ == "__main__":
    L = [int(x) for x in open(sys.argv[1])]
    print("P" if P(L) else "NOT P")
