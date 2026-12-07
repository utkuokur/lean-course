import Mathlib.Data.Nat.Prime.Defs

/-! Docstring -/

theorem x : Nat.Prime 2 := {
  not_isUnit h :=
    let ⟨ ⟨val, inv, val_inv, _inv_val⟩, (h : val = 2) ⟩ := h
    match inv with
    | 0 => Nat.noConfusion val_inv
    | inv0 + 1 =>
      match val with
      | 0 => Nat.zero_ne_add_one 1 h
      | 1 => Nat.zero_ne_add_one 0 (Nat.succ.inj h)
      | 2 => Nat.add_one_ne_zero (2 * inv0) (Nat.succ.inj val_inv)
      | k+3 => Nat.add_one_ne_zero k <| Nat.succ.inj <| Nat.succ.inj h
  isUnit_or_isUnit a b h := match a, b with
  | 0, b => False.elim <|
    Nat.add_one_ne_zero 1 (h.trans (Nat.zero_mul b))
  | _, 0 => False.elim <| Nat.add_one_ne_zero 1 h
  | 1, _ => .inl ⟨⟨1, 1, rfl, rfl⟩, rfl⟩
  | _, 1 => .inr ⟨⟨1, 1, rfl, rfl⟩, rfl⟩
  | a+2, b+2 => False.elim <|
    Nat.zero_ne_add_one (a + ((a+2)*b + (a+1))) <|
      Eq.trans (Nat.succ.inj (Nat.succ.inj h)) <|
        Nat.add_comm ((a+2) * (b+1)) a
}
