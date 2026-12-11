import Base

# O(N) iterative DP climbing stairs (tail-recursive -> compiles to a loop in Bend 2).
def ways_go(n: Nat, a: Nat, +b: Nat) -> Nat:
  match n:
    case 0n:
      a
    case 1n+p:
      ways_go(p, b, Nat.add(a, b))

def ways(+N: Nat) -> Nat:
  ways_go(N, 1n, 1n)
