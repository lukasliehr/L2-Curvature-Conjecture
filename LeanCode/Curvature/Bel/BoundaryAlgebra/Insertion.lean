import Curvature.Bel.BoundaryAlgebra.Gram

/-!
# Insertion of a transverse field in the metric volume

Lemma 19.23 (`st:bel:boundary`), parts (a) and (b). A normalized
transversal determines the signed three-form independently of the
choice of representative modulo the tangent hyperplane.
-/

open Module Set
noncomputable section

namespace Curvature.Bel.BoundaryAlgebra

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V ≃ₗ[ℝ] Dual ℝ V) (o : Orientation ℝ V Slot)

def insertion (Y : Spatial → V) : Dual ℝ V where
  toFun X := volume L o (Fin.cons X Y)
  map_add' X Z := (volume L o).toMultilinearMap.cons_add Y X Z
  map_smul' c X := (volume L o).toMultilinearMap.cons_smul Y c X

theorem insertion_scale (X : V) (Y : Spatial → V) (c : ℝ) :
    volume L o (Fin.cons (c • X) Y) = c * volume L o (Fin.cons X Y) :=
  map_smul (insertion L o Y) c X

theorem insertion_tangent (Y : Spatial → V) :
    Submodule.span ℝ (range Y) ≤ LinearMap.ker (insertion L o Y) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  apply (volume L o).map_eq_zero_of_eq (Fin.cons (Y i) Y) (i := 0) (j := i.succ)
  · rw [Fin.cons_zero,Fin.cons_succ]
  · exact Ne.symm (Fin.succ_ne_zero i)

theorem insertion_eq (u v W : V) (Y : Spatial → V)
    (ht : Submodule.span ℝ (range Y) = LinearMap.ker (L W))
    (hu : L W u = -1) (hv : L W v = -1) :
    volume L o (Fin.cons u Y) = volume L o (Fin.cons v Y) := by
  have hh : u - v ∈ Submodule.span ℝ (range Y) := by
    rw [ht,LinearMap.mem_ker,map_sub,hu,hv,sub_self]
  have he := LinearMap.mem_ker.mp (insertion_tangent L o Y hh)
  rw [map_sub] at he
  exact sub_eq_zero.mp he

theorem insertion_pairing (X J W : V) (Y : Spatial → V)
    (ht : Submodule.span ℝ (range Y) = LinearMap.ker (L W))
    (hx : L W X = -1) :
    volume L o (Fin.cons J Y) = -L W J * volume L o (Fin.cons X Y) := by
  have hh : J + L W J • X ∈ Submodule.span ℝ (range Y) := by
    rw [ht,LinearMap.mem_ker,map_add,map_smul,hx,smul_eq_mul,mul_neg_one,add_neg_cancel]
  have he := LinearMap.mem_ker.mp (insertion_tangent L o Y hh)
  rw [map_add,map_smul,smul_eq_mul] at he
  rw [neg_mul]
  exact eq_neg_of_add_eq_zero_left he

/-- Sign of the pulled-back form relative to the orientation selected by
the transversal X and the given tangent chart columns. -/
def signedDensity (X J : V) (Y : Spatial → V) : ℝ :=
  if volume L o (Fin.cons X Y) < 0 then -volume L o (Fin.cons J Y)
  else volume L o (Fin.cons J Y)

variable [FiniteDimensional ℝ V]

theorem weight_smul (hd : finrank ℝ V = 4) (c : ℝ) (X : V) (Y : Spatial → V) :
    weight L (c • X) Y = |c| * weight L X Y := by
  let w := (basisOfDim hd).orientation
  rw [weight_eq L w hd,insertion_scale,abs_mul,weight_eq L w hd]

theorem weight_eq_of_pairing (hd : finrank ℝ V = 4) (X X' W : V) (Y : Spatial → V)
    (ht : Submodule.span ℝ (range Y) = LinearMap.ker (L W))
    (hu : L W X = -1) (hv : L W X' = -1) :
    weight L X Y = weight L X' Y := by
  let w := (basisOfDim hd).orientation
  rw [weight_eq L w hd,weight_eq L w hd,insertion_eq L w X X' W Y ht hu hv]

/-- Both signs of the transverse pairing. This uses only the tangent
hyperplane and the normalization, so the same proof covers a spacelike
or null hypersurface. -/
theorem signed_density (hd : finrank ℝ V = 4) (X J W A : V) (Y : Spatial → V)
    (ht : Submodule.span ℝ (range Y) = LinearMap.ker (L W))
    (ha : L W A = -1) (hs : ∀ a b, L a b = L b a) :
    (L W X < 0 → signedDensity L o X J Y = -L J W * weight L A Y) ∧
    (0 < L W X → signedDensity L o X J Y = L J W * weight L A Y) := by
  simp only [signedDensity,weight_eq L o hd,insertion_pairing L o A X W Y ht ha,
    insertion_pairing L o A J W Y ht ha,hs J W]
  let r := volume L o (Fin.cons A Y)
  rcases lt_trichotomy r 0 with hr|hr|hr
  · rw [abs_of_neg hr]
    constructor
    · intro hx
      rw [if_pos (mul_neg_of_pos_of_neg (neg_pos.mpr hx) hr)]
      ring
    · intro hx
      rw [if_neg (mul_pos_of_neg_of_neg (neg_neg_of_pos hx) hr).not_gt]
      ring
  · simp [show volume L o (Fin.cons A Y) = 0 from hr]
  · rw [abs_of_pos hr]
    constructor
    · intro hx
      rw [if_neg (mul_pos (neg_pos.mpr hx) hr).not_gt]
    · intro hx
      rw [if_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hx) hr)]
      ring

end Curvature.Bel.BoundaryAlgebra
