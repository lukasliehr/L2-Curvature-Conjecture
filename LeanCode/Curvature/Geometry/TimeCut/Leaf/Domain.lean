import Curvature.Geometry.TimeCut.Leaf.Atlas

/-!
# Adjusted flattening coordinates on a time cut

For `st:finite-P1:cauchy-restriction`, keep the zero plane at the
central level even at an interior time. The sign of the first component
is chosen to point inward at either attained endpoint. The spatial
components are exactly those of the given ambient chart.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.TimeCut.Patch

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {t : M → ℝ} {K J : Time.Domain}
    {p : Cut t K} (P : Patch I J t K p)

def window : Set Temporal.Model :=
  P.V ∩ {y | t p.val ∈ K.ends ∨ 0 < P.ε * y.1 + P.shift}

theorem window_open : IsOpen P.window := by
  apply P.isOpen.inter
  by_cases hk : t p.val ∈ K.ends
  · simp [hk]
  · simp only [hk,false_or]
    exact isOpen_lt continuous_const (by fun_prop)

theorem window_mem : P.flat.e p.val ∈ P.window := by
  refine ⟨P.center,?_⟩
  by_cases hk : t p.val ∈ K.ends
  · exact Or.inl hk
  · right
    have he := P.source_half P.mem_source
    rw [P.into_zero,P.flat.center,mul_zero,zero_add] at he
    rw [P.flat.center,mul_zero,zero_add]
    exact lt_of_le_of_ne he (Ne.symm (mt P.boundary.mp hk))

def turn (y : Temporal.Model) : Temporal.Model := (P.ε * y.1,y.2)

theorem turn_smooth : ContDiff ℝ ∞ P.turn := by
  unfold turn
  fun_prop

@[simp] theorem turn_turn (y : Temporal.Model) : P.turn (P.turn y) = y := by
  simp only [turn,← mul_assoc,P.sign,one_mul]

def domain : Set (Cut t K) := Subtype.val ⁻¹' (P.flat.e.source ∩ P.flat.e ⁻¹' P.window)

def imageSide : Set Temporal.Model :=
  P.turn ⁻¹' P.window ∩ {y | t p.val ∈ K.ends → 0 ≤ y.1}

theorem domain_open : IsOpen P.domain :=
  (P.flat.continuous.isOpen_inter_preimage P.flat.open_source P.window_open).preimage
    continuous_subtype_val

theorem domain_mem : p ∈ P.domain := ⟨P.flat.mem,P.window_mem⟩

theorem imageSide_apply {z : Cut t K} (hz : z ∈ P.domain) :
    P.turn (P.flat.e z.val) ∈ P.imageSide := by
  change P.turn (P.turn (P.flat.e z.val)) ∈ P.window ∧
    (t p.val ∈ K.ends → 0 ≤ P.ε * (P.flat.e z.val).1)
  rw [P.turn_turn]
  refine ⟨hz.2,fun hk => ?_⟩
  have he := P.source_half (q := z) ⟨hz.1,hz.2.1⟩
  rwa [P.into_zero,P.boundary.mpr hk,add_zero] at he

theorem imageSide_inverse {y : Temporal.Model} (hy : y ∈ P.imageSide) :
    P.turn y ∈ P.flat.e.target ∧ t (P.flat.e.symm (P.turn y)) ∈ K.carrier := by
  rw [← P.side _ hy.1.1]
  rcases hy.1.2 with he|he
  · rw [P.boundary.mpr he,add_zero]
    change 0 ≤ (P.turn (P.turn y)).1
    rw [P.turn_turn]
    exact hy.2 he
  · exact he.le

open Classical in
def inversePoint (y : Temporal.Model) : Cut t K :=
  if hy : y ∈ P.imageSide then ⟨P.flat.e.symm (P.turn y),(P.imageSide_inverse hy).2⟩ else p

theorem inversePoint_val {y : Temporal.Model} (hy : y ∈ P.imageSide) :
    (P.inversePoint y).val = P.flat.e.symm (P.turn y) := by
  rw [inversePoint,dif_pos hy]

def coordinates : PartialEquiv (Cut t K) Temporal.Model where
  toFun z := P.turn (P.flat.e z.val)
  invFun := P.inversePoint
  source := P.domain
  target := P.imageSide
  map_source' _ := P.imageSide_apply
  map_target' := by
    intro y hy
    have hm := (P.imageSide_inverse hy).1
    change (P.inversePoint y).val ∈ P.flat.e.source ∧ P.flat.e (P.inversePoint y).val ∈ P.window
    rw [P.inversePoint_val hy,P.flat.e.right_inv hm]
    exact ⟨P.flat.e.map_target hm,hy.1⟩
  left_inv' := by
    intro z hz
    apply Subtype.ext
    rw [P.inversePoint_val (P.imageSide_apply hz),P.turn_turn,P.flat.e.left_inv hz.1]
  right_inv' := by
    intro y hy
    rw [P.inversePoint_val hy,P.flat.e.right_inv (P.imageSide_inverse hy).1,P.turn_turn]

theorem coordinates_apply (z : Cut t K) : P.coordinates z = P.turn (P.flat.e z.val) := rfl

theorem coordinates_symm {y : Temporal.Model} (hy : y ∈ P.coordinates.target) :
    (P.coordinates.symm y).val = P.flat.e.symm (P.turn y) := P.inversePoint_val hy

theorem coordinates_continuous : ContinuousOn P.coordinates P.coordinates.source :=
  P.turn_smooth.continuous.comp_continuousOn
    (P.flat.continuous.comp continuous_subtype_val.continuousOn (fun _ hz => hz.1))

theorem coordinates_continuous_inv : ContinuousOn P.coordinates.symm P.coordinates.target := by
  rw [Topology.IsEmbedding.subtypeVal.continuousOn_iff]
  exact (P.flat.continuous_inv.comp P.turn_smooth.continuous.continuousOn
    (fun _ h => (P.imageSide_inverse h).1)).congr (fun _ h => P.coordinates_symm h)

theorem coordinates_level (z : Cut t K) (hz : z ∈ P.coordinates.source) :
    t z.val = t p.val ↔ (P.coordinates z).1 = 0 := by
  rw [P.flat.level _ hz.1]
  change _ ↔ P.ε * (P.flat.e z.val).1 = 0
  have hn : P.ε ≠ 0 := fun h => by have := P.sign; rw [h,zero_mul] at this; exact zero_ne_one this
  rw [mul_eq_zero,or_iff_right hn]

end Curvature.TimeCut.Patch
