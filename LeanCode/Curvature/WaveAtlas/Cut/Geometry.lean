import Curvature.WaveAtlas.Cut.Frobenius
import Curvature.WaveAtlas.Constraints

/-!
# Smooth positive filled metrics and their constraints

On the entire chart the filled metric is a convex combination
with the Euclidean metric. On the open plateau the actual fields
and all their jets agree. This gives maximality and both vacuum
constraints there, independently of the behavior in the annulus.
-/

open Filter MeasureTheory Metric Module Set Matrix Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.WaveAtlas

open Harmonic (X metricMatrix)
open Weighted.TensorChange (Comparable)
open Einstein (Mat)
open Einstein.ConstraintFields (Field)
local notation "S" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    {r R Λ M : ℝ} {N : ℕ} {L : Layout Y r R N}
    {A : Type*} {B : ℕ → ℝ}

namespace Cut

theorem convex_metric {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hΛ : 1 ≤ Λ)
    {G : Mat 3} (hg : G.PosDef) (hb : Comparable G Λ⁻¹ Λ) :
    (1 + t • (G-1)).PosDef ∧ Comparable (1 + t • (G-1)) Λ⁻¹ Λ := by
  rw [show 1 + t • (G-1) = t • G + (1-t) • (1 : Mat 3) by
    rw [smul_sub,sub_smul,one_smul]; abel]
  have ht' := sub_nonneg.mpr ht.2
  constructor
  · rcases ht.1.eq_or_lt with h|h
    · rw [← h,zero_smul,sub_zero,one_smul,zero_add]
      exact Matrix.PosDef.one
    exact (hg.smul h).add_posSemidef (Matrix.PosSemidef.one.smul ht')
  · intro v
    rw [add_mulVec,smul_mulVec,smul_mulVec,one_mulVec,dotProduct_add,dotProduct_smul,
      dotProduct_smul,smul_eq_mul,smul_eq_mul,← Symmetric.inner_eq_dot v v,
      real_inner_self_eq_norm_sq]
    obtain ⟨hl,hu⟩ := hb v
    have h₁ := mul_le_of_le_one_left (sq_nonneg ‖v‖) (inv_le_one_of_one_le₀ hΛ)
    have h₂ := le_mul_of_one_le_left (sq_nonneg ‖v‖) hΛ
    constructor <;> linarith only [mul_le_mul_of_nonneg_left hl ht.1,
      mul_le_mul_of_nonneg_left hu ht.1,mul_le_mul_of_nonneg_left h₁ ht',
      mul_le_mul_of_nonneg_left h₂ ht']

end Cut

namespace Cutoffs

variable (C : Cutoffs L)

theorem packed_first (g : BilinearField S Y) (i : L.Patches) :
    Cut.pack ∘ Einstein.Filled.deviation (C.first g i) = C.χ i • deviation (L.θ i) g := by
  funext x
  have he : Einstein.Filled.deviation (C.first g i) x =
      C.χ i x • (metricMatrix (L.θ i) g x - 1) := by
    change 1 + _ - (1 : Mat 3) = _
    rw [add_sub_cancel_left]
    rfl
  rw [Function.comp_apply,he,map_smul,Pi.smul_apply']
  apply congrArg
  ext j
  change (metricMatrix (L.θ i) g x - 1) j.1 j.2 = _
  rw [Matrix.sub_apply,Matrix.one_apply]
  rfl

theorem packed_second (k : BilinearField S Y) (i : L.Patches) :
    Cut.pack ∘ C.second k i = C.χ i • array (L.θ i) k := by
  funext x
  exact map_smul Cut.pack (C.χ i x) (metricMatrix (L.θ i) k x)

end Cutoffs

namespace Input

variable [IsManifold S ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y]
    (P : Input L A Λ M B) (C : Cutoffs L) (α : A) (i : L.Patches)

theorem filled_smooth :
    ContDiff ℝ ∞ (C.first (P.g α) i) ∧ ContDiff ℝ ∞ (C.second (P.k α) i) := by
  have hg := Harmonic.smooth_metricMatrix (P.metric α) (L.θ_atlas i)
  have hk := Harmonic.Buffered.smooth_k (L.θ_atlas i) (P.regular α)
  rw [L.θ_target] at hg hk
  exact ⟨contDiff_const.add (CutoffEstimates.smooth (C.smooth i) (C.support i)
    (hg.sub contDiffOn_const)),CutoffEstimates.smooth (C.smooth i) (C.support i) hk⟩

theorem filled_point (x : X) :
    (C.first (P.g α) i x).PosDef ∧ Comparable (C.first (P.g α) i x) Λ⁻¹ Λ ∧
      (C.second (P.k α) i x).IsSymm := by
  by_cases hx : x ∈ Domains.D r R i
  · have hm := (L.θ_target i).symm.le hx
    have hh := Cut.convex_metric (C.range i x) P.lower
      ((Harmonic.coordinate_metric (P.metric α) (L.θ_atlas i)).pos _ hm)
      ((P.controlled α).patch_comparison i hm)
    exact ⟨hh.1,hh.2,(second_symmetric (P.datum α) (L.θ_atlas i) hm).smul (C.χ i x)⟩
  rw [(C.outside (P.g α) (P.k α) i hx).1,(C.outside (P.g α) (P.k α) i hx).2]
  refine ⟨Matrix.PosDef.one,fun v => ?_,Matrix.isSymm_zero⟩
  rw [one_mulVec,← Symmetric.inner_eq_dot v v,real_inner_self_eq_norm_sq]
  exact ⟨mul_le_of_le_one_left (sq_nonneg _) (inv_le_one_of_one_le₀ P.lower),
    le_mul_of_one_le_left (sq_nonneg _) P.lower⟩

theorem filled_patch :
    Einstein.ConstraintFields.Patch univ (C.first (P.g α) i) (C.second (P.k α) i) := by
  obtain ⟨hg,hk⟩ := P.filled_smooth C α i
  exact ⟨isOpen_univ,RicciCoordinates.coord_regular hg.contDiffOn,
    RicciCoordinates.coord_regular hk.contDiffOn,fun x _ => (P.filled_point C α i x).1,
    fun x _ => (P.filled_point C α i x).2.2⟩

theorem filled_constraints :
    EqOn (Einstein.ConstraintFields.trace (C.first (P.g α) i) (C.second (P.k α) i))
      (fun _ => 0) (Domains.O r R i) ∧
    Einstein.ConstraintFields.Vacuum (Domains.O r R i) (C.first (P.g α) i) (C.second (P.k α) i) :=
  WaveAtlas.constraints (P.datum α) (L.θ_atlas i) (Domains.O r R i).isOpen
    ((Domains.O_sub L.r_mem.1 R i).trans (L.θ_target i).symm.subset)
    (fun _ hx => (C.agree _ (P.k α) i hx).1) (fun _ hx => (C.agree (P.g α) _ i hx).2)

end Input
end Curvature.WaveAtlas
