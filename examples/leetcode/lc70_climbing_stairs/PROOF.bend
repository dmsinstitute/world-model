# Verified Bend 2 proof for LC 70 Climbing Stairs against FEL-generated LAWS.bend.
import Base
import ./Impl.bend as Impl
import ./LAWS.bend as Laws

def disc(b: Bool) -> Type:
  match b:
    case False{}:
      Unit
    case True{}:
      Empty

def empty_elim(-A: Type, e: Empty) -> A:
  match e:

def false_eq_true(e: {False{} == True{} : Bool}) -> Empty:
  %e : disc(_)
  Unit{}

def sub_zero(n: Nat) -> {n == Nat.sub(n, 0n) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      {==}

def add_zero_r(a: Nat) -> {Nat.add(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      %add_zero_r(p) : {1n+Nat.add(p, 0n) == 1n+_ : Nat}
      {==}

def add_succ_r(a: Nat, b: Nat) -> {1n+Nat.add(a, b) == Nat.add(a, 1n+b) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      %add_succ_r(p, b) : {1n+1n+Nat.add(p, b) == 1n+_ : Nat}
      {==}

def add_comm(+a: Nat, +b: Nat) -> {Nat.add(a, b) == Nat.add(b, a) : Nat}:
  match a:
    case 0n:
      Equal.sym(Nat, Nat.add(b, 0n), b, add_zero_r(b))
    case 1n+p:
      %add_succ_r(b, p) : {1n+Nat.add(p, b) == _ : Nat}
      %add_comm(p, b) : {1n+Nat.add(p, b) == 1n+_ : Nat}
      {==}

def add_assoc(a: Nat, b: Nat, c: Nat) -> {Nat.add(Nat.add(a, b), c) == Nat.add(a, Nat.add(b, c)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      %add_assoc(p, b, c) : {1n+Nat.add(Nat.add(p, b), c) == 1n+_ : Nat}
      {==}

def add_assoc_sym(a: Nat, b: Nat, c: Nat) -> {Nat.add(a, Nat.add(b, c)) == Nat.add(Nat.add(a, b), c) : Nat}:
  Equal.sym(Nat, Nat.add(Nat.add(a, b), c), Nat.add(a, Nat.add(b, c)), add_assoc(a, b, c))

def add_interchange(+a1: Nat, +a2: Nat, +b1: Nat, +b2: Nat) -> {Nat.add(Nat.add(a1, b1), Nat.add(a2, b2)) == Nat.add(Nat.add(a1, a2), Nat.add(b1, b2)) : Nat}:
  %add_assoc_sym(a1, b1, Nat.add(a2, b2)) : {_ == Nat.add(Nat.add(a1, a2), Nat.add(b1, b2)) : Nat}
  %add_assoc_sym(a1, a2, Nat.add(b1, b2)) : {Nat.add(a1, Nat.add(b1, Nat.add(a2, b2))) == _ : Nat}
  %add_assoc(b1, a2, b2) : {Nat.add(a1, _) == Nat.add(a1, Nat.add(a2, Nat.add(b1, b2))) : Nat}
  %add_assoc(a2, b1, b2) : {Nat.add(a1, Nat.add(Nat.add(b1, a2), b2)) == Nat.add(a1, _) : Nat}
  %add_comm(b1, a2) : {Nat.add(a1, Nat.add(Nat.add(b1, a2), b2)) == Nat.add(a1, Nat.add(_, b2)) : Nat}
  {==}

def ways_go_add(n: Nat, +a1: Nat, +b1: Nat, +a2: Nat, +b2: Nat) -> {Impl.ways_go(n, Nat.add(a1, a2), Nat.add(b1, b2)) == Nat.add(Impl.ways_go(n, a1, b1), Impl.ways_go(n, a2, b2)) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      %add_interchange(a1, a2, b1, b2) : {Impl.ways_go(p, Nat.add(b1, b2), _) == Nat.add(Impl.ways_go(p, b1, Nat.add(a1, b1)), Impl.ways_go(p, b2, Nat.add(a2, b2))) : Nat}
      ways_go_add(p, b1, Nat.add(a1, b1), b2, Nat.add(a2, b2))

def Laws.base_zero():
  {==}

def Laws.base_one():
  {==}

def Laws.recurrence(N, h0):
  match N:
    case 0n:
      empty_elim({Impl.ways(0n) == Nat.add(Impl.ways(Nat.sub(0n, 1n)), Impl.ways(Nat.sub(0n, 2n))) : Nat}, false_eq_true(h0))
    case 1n:
      empty_elim({Impl.ways(1n) == Nat.add(Impl.ways(Nat.sub(1n, 1n)), Impl.ways(Nat.sub(1n, 2n))) : Nat}, false_eq_true(h0))
    case 2n+p:
      %sub_zero(p) : {Impl.ways_go(p, 2n, 3n) == Nat.add(Impl.ways_go(p, 1n, 2n), Impl.ways_go(_, 1n, 1n)) : Nat}
      ways_go_add(p, 1n, 2n, 1n, 1n)
