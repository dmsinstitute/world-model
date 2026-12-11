# Verified Bend 2 proof for Vault against FEL-generated LAWS.bend.
import Base
import ./Impl.bend as Impl
import ./LAWS.bend as Laws

def nat_ge_zero(n: Nat) -> {Nat.is_ge(n, 0n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      {==}

def nat_le_refl(n: Nat) -> {Nat.is_le(n, n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      nat_le_refl(p)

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

def nat_le_succ(+x: Nat, +y: Nat, h: {Nat.is_le(x, y) == True{} : Bool}) -> {Nat.is_le(x, 1n+y) == True{} : Bool}:
  match x y:
    case 0n _:
      {==}
    case 1n+xp 0n:
      empty_elim({Nat.is_le(1n+xp, 1n) == True{} : Bool}, false_eq_true(h))
    case 1n+xp 1n+yp:
      nat_le_succ(xp, yp, h)

def nat_sub_le(+a: Nat, +b: Nat) -> {Nat.is_le(Nat.sub(a, b), a) == True{} : Bool}:
  match a b:
    case 0n _:
      {==}
    case 1n+ap 0n:
      nat_le_refl(1n+ap)
    case 1n+ap 1n+bp:
      nat_le_succ(Nat.sub(ap, bp), ap, nat_sub_le(ap, bp))

def withdraw_step_bounded(+bal: Nat, +c: Nat, ok: Bool) -> {Nat.is_le(Impl.balance_of(Impl.withdraw_step(bal, c, ok)), bal) == True{} : Bool}:
  match ok:
    case True{}:
      nat_sub_le(bal, c)
    case False{}:
      nat_le_refl(bal)

def Laws.deposit_adds(V, C, h0):
  match V:
    case Impl.Vault{bal}:
      {==}

def Laws.preserves_solvency(V, C, h0):
  nat_ge_zero(Impl.balance_of(Impl.withdraw(V, C)))

def Laws.withdraw_bounded(V, C, h0):
  match V:
    case Impl.Vault{bal}:
      withdraw_step_bounded(bal, C, Nat.is_le(C, bal))
