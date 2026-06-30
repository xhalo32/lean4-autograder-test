import AutograderLib

inductive MyBool : Type where
  | true
  | false

@[irreducible, autogradedDef 1]
def nandb (b1 : MyBool) (b2 : MyBool) : MyBool := match b1, b2 with
  | .true, .true => .false
  | _, _ => .true

unseal nandb in
@[autogradedProof 1]
theorem nandb_test1 : nandb .true  .false = .true := by rfl
