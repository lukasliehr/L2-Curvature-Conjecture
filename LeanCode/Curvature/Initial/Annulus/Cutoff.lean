import Curvature.Initial.Annulus
import Curvature.Initial.RadialCutoff
import Curvature.LinearAlgebra.OrderedSpectrum

/-!
# Annular cutoff and trace projection

Definition 43.3 (`st:annulus:cutoff-data`) and Lemma 43.4
(`st:fm054-1:cutoff-profile`). A cutoff need not be nonnegative
or bounded by one on the transition annulus. Its actual order-zero
norm enters the input threshold.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Annulus

open Extension.Classical (X Matrix3 project classicalPartial)
open Weighted (JetIndex zeroIndex)

structure Cutoff where
  χ : X → ℝ
  smooth : ContDiff ℝ ∞ χ
  radial : ∀ x y, ‖x‖ = ‖y‖ → χ x = χ y
  inner : ∀ x, ‖x‖ ≤ 3 → χ x = 1
  outer : ∀ x, 4 ≤ ‖x‖ → χ x = 0

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem norm_le_cNorm {K : Set X} {x : X} (hx : x ∈ K) (m : ℕ) (u : X → E) :
    ‖u x‖ₑ ≤ cNorm K m u := by
  let f (α : JetIndex m) := ⨆ z ∈ K, ‖classicalPartial α.val u z‖ₑ
  refine le_trans ?_ (Finset.single_le_sum (f := f) (fun _ _ => zero_le)
    (Finset.mem_univ (zeroIndex m)))
  exact le_iSup₂_of_le x hx (by
    simp only [Weighted.zeroIndex_val,classicalPartial,Sobolev.coordinateDirections_zero,
      Sobolev.directional,le_refl])

theorem cNorm_finite {u : X → E} (hu : ContDiff ℝ ∞ u) (hk : HasCompactSupport u) (m : ℕ) :
    cNorm univ m u < ⊤ := by
  apply ENNReal.sum_lt_top.mpr
  intro α _
  have hc : Continuous (classicalPartial α.val u) := by
    rw [classicalPartial,← Mixed.derivs_axis]
    exact (contDiffOn_univ.mp (Mixed.smooth_derivs Sobolev.axis hu.contDiffOn
      isOpen_univ α.val)).continuous
  have hs : HasCompactSupport (classicalPartial α.val u) := by
    unfold classicalPartial
    induction Sobolev.coordinateDirections α.val with
    | nil => exact hk
    | cons i l ih => exact ih.fderiv_apply ℝ i
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuous hc
  refine lt_of_le_of_lt (b := ENNReal.ofReal B) (iSup₂_le fun x _ => ?_) ENNReal.ofReal_lt_top
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hB x)

theorem cutoff_exists : Nonempty Cutoff := by
  obtain ⟨hs,_,_,hr,h⟩ := radial_cutoff (V := X) (by norm_num : (0:ℝ) < 3)
    (by norm_num : (3:ℝ) < 4)
  exact ⟨⟨_,hs,hr,fun x => (h x).2.1,fun x => (h x).2.2⟩⟩

namespace Cutoff

variable (c : Cutoff)

theorem compact : HasCompactSupport c.χ := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:X) 4) ?_
  exact fun x hx => mem_closedBall_zero_iff.mpr (le_of_not_gt fun h => hx (c.outer x h.le))

theorem finite (m : ℕ) : cNorm univ m c.χ < ⊤ := cNorm_finite c.smooth c.compact m

def size (m : ℕ) := (cNorm univ m c.χ).toReal

theorem pointwise (m : ℕ) (x : X) : ‖c.χ x‖ ≤ c.size m := by
  have h := ENNReal.toReal_mono (c.finite m).ne (norm_le_cNorm (mem_univ x) m c.χ)
  simpa only [toReal_enorm,size] using h

theorem one_le : 1 ≤ c.size 0 := by
  have h := c.pointwise 0 0
  rwa [c.inner 0 (by simp),norm_one] at h

def metric (g : X → Matrix3) (x : X) := 1 + c.χ x • (g x - 1)
def second (g k : X → Matrix3) (x : X) := project (c.metric g x) (c.χ x • k x)

theorem symmetric {g k : X → Matrix3} {x : X} (hg : (g x).IsSymm) (hk : (k x).IsSymm) :
    (c.metric g x).IsSymm ∧ (c.second g k x).IsSymm := by
  have he : (c.metric g x).IsSymm := Matrix.isSymm_one.add ((hg.sub Matrix.isSymm_one).smul _)
  exact ⟨he,(hk.smul _).sub (he.smul _)⟩

theorem open_positive {g : X → Matrix3} {U : Set X} (hu : IsOpen U)
    (hg : ContDiffOn ℝ ∞ g U) (hs : ∀ x ∈ U, (g x).IsSymm) :
    IsOpen {x ∈ U | (c.metric g x).PosDef} := by
  let F : U → {A : Matrix3 // A.IsSymm} := fun x =>
    ⟨c.metric g x, (c.symmetric (hs x x.property) (hs x x.property)).1⟩
  have hc : Continuous F := by
    apply Continuous.subtype_mk
    exact continuousOn_iff_continuous_restrict.mp
      (continuousOn_const.add (c.smooth.continuous.continuousOn.smul
        (hg.continuousOn.sub continuousOn_const)))
  have he : {x ∈ U | (c.metric g x).PosDef} =
      Subtype.val '' (F ⁻¹' {A | A.val.PosDef}) :=
    Set.ext fun x => ⟨fun hx => ⟨⟨x,hx.1⟩,hx.2,rfl⟩,by
      rintro ⟨y,hy,rfl⟩
      exact ⟨y.property,hy⟩⟩
  rw [he]
  exact hu.isOpenMap_subtype_val _ ((Symmetric.isOpen_posDef (Fin 3)).preimage hc)

end Cutoff
end Curvature.Initial.Annulus
