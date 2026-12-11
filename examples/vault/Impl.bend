import Base

type Vault is Data:
  Vault{bal: Nat}

def balance_of(+V: Vault) -> Nat:
  match V:
    case Vault{bal}:
      bal

def deposit(+V: Vault, +C: Nat) -> Vault:
  match V:
    case Vault{bal}:
      Vault{Nat.add(bal, C)}

def withdraw_step(+bal: Nat, +c: Nat, ok: Bool) -> Vault:
  match ok:
    case True{}:
      Vault{Nat.sub(bal, c)}
    case False{}:
      Vault{bal}

def withdraw(+V: Vault, +C: Nat) -> Vault:
  match V:
    case Vault{bal}:
      withdraw_step(bal, C, Nat.is_le(C, bal))
