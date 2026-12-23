import Curvature.Elliptic.ReferenceLapse.Quotient
import Curvature.Geometry.IsometricPullbacks.Intrinsic
import Curvature.LowReference.Export.Result
import Curvature.Terminal.WindowSize

/-!
# Intrinsic sizes of a signed cap

For `st:fd180-6:input`. A change of sign of the second form changes no intrinsic size `P_j`: every
covariant derivative of the second form is multiplied by the same sign, and the squared lengths
agree pointwise. The unsigned pair `z♯(x) = (g_o(4x),4k_o(4x))` of a reference datum is complete
maximal vacuum initial data on `ℝ³`, and `sharpSize` is its size `P_j(ℝ³,z♯)`. The initial map of a
selected product of a signed datum is an isometry from the labels onto the initial leaf and pulls
the second form back to `q` times the second form of `z♯`. Hence `P_j(Σ₀) = P_j(ℝ³,z♯)`.
-/

open MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.LowReference.SignedInput

attribute [-instance] Strategy.Selected.intervalCharts Strategy.Selected.intervalManifold

open Atoms.NormalizedWeights (scaleH scaleK)
open Extension.Classical (ReferenceData Setup matrixField)
open Extension.Classical.Final (metricField metricField_apply)
open Harmonic (X)
open Initial.Annulus (Parameters)
open Registration (Sharp.metric Sharp.second Sharp.Valid)
open Restart.GraphSlab (interval)
open Selected (BufferNumbers SelectedProduct SignedDatum SignedNumbers)
open Strategy.NormalGraph (SpaceData)
open Terminal (InputChoices)

local notation "S₃" => 𝓘(ℝ,X)

universe u

/-! ### The sign of the second form -/

section Sign

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold 𝓘(ℝ,X) ∞ M]
    {g k k' : BilinearField 𝓘(ℝ,X) M} (hg : IsRiemannian 𝓘(ℝ,X) g)

/-- A scalar factor passes through all covariant derivatives. -/
theorem covJets_smul {q : ℕ} {F F' : Tensor.Field X M 0 q}
    (hF : Coarea.RegularTensor 𝓘(ℝ,X) Initial.basis ∞ F)
    (hF' : Coarea.RegularTensor 𝓘(ℝ,X) Initial.basis ∞ F') {s : ℝ} (he : F' = s • F) (j : ℕ) :
    hg.covJets hF' j = s • hg.covJets hF j := by
  subst he
  have h : SameConnection 𝓘(ℝ,X) g g := by
    simpa only [one_smul] using sameConnection_scale (I := 𝓘(ℝ,X)) g one_pos
  exact Cap.jets_smul _ hg.toSmoothMetric hg.toSmoothMetric h hF s j

theorem ofFormField_smul (s : ℝ) (k : BilinearField 𝓘(ℝ,X) M) :
    Tensor.ofFormField (s • k) = s • Tensor.ofFormField k := by
  funext x
  haveI := tangent_finite 𝓘(ℝ,X) x
  exact Strategy.NormalGraph.ofBilinear_smul s (k x).toBilinForm

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

/-- `P_m(M,g,sk) = P_m(M,g,k)` for `|s| = 1`. -/
theorem intrinsicSize_sign
    (hk : Coarea.RegularTensor 𝓘(ℝ,X) Initial.basis ∞ (Tensor.ofFormField k))
    (hk' : Coarea.RegularTensor 𝓘(ℝ,X) Initial.basis ∞ (Tensor.ofFormField k'))
    {s : ℝ} (hs : |s| = 1) (he : k' = s • k) (m : ℕ) :
    hg.intrinsicSize hk' m = hg.intrinsicSize hk m := by
  refine Finset.sum_congr rfl fun j _ => congrArg (hg.tensorL2 (hg.ricciJetTensor j) + ·) ?_
  rw [covJets_smul hg hk hk' ((congrArg Tensor.ofFormField he).trans (ofFormField_smul s k)) (j+1)]
  refine eLpNorm_congr_norm_ae (.of_forall fun x => ?_)
  rw [Pi.smul_apply,Elliptic.ReferenceLapse.tensorNorm_smul hg,hs,one_mul]

end Sign

/-- The sizes `P_m` of two data agree when a diffeomorphism pulls back the metric to the metric and
the second form to s times the second form, `|s| = 1`. -/
theorem size_of_isometry (L L' : MaximalData) (Φ : L.M ≃ₘ^∞⟮𝓘(ℝ,X),𝓘(ℝ,X)⟯ L'.M) {s : ℝ}
    (hs : |s| = 1) (hg : inducedField 𝓘(ℝ,X) 𝓘(ℝ,X) Φ L'.g = L.g)
    (hk : inducedField 𝓘(ℝ,X) 𝓘(ℝ,X) Φ L'.k = s • L.k) (m : ℕ) : L'.P m = L.P m := by
  have h : Coarea.RegularTensor 𝓘(ℝ,X) Initial.basis ∞ (Tensor.ofFormField (s • L.k)) :=
    (ofFormField_smul s L.k).symm ▸ L.k_regular.coarea.smul s
  exact (IsometricPullback.intrinsicSize Φ L.metric L'.metric hg h L'.k_regular.coarea hk
    m).symm.trans (intrinsicSize_sign L.metric L.k_regular.coarea h hs rfl m)

/-! ### The unsigned pair -/

section Cap

variable {c : Extension.Classical.Choices} {A : Setup c} (Z : ReferenceData A)

theorem second_scaled : metricField (scaleK 1 Z.k) = Sharp.second Z := by
  funext x
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  have h : matrixField (scaleK 1 Z.k) x = (4:ℝ) • matrixField Z.k ((4:ℝ) • x) := by
    rw [Initial.Physical.second_eq]
    rfl
  refine (metricField_apply _ x v w).trans ?_
  rw [h,Matrix.smul_mulVec,dotProduct_smul]
  exact congrArg ((4:ℝ) * ·) (metricField_apply Z.k ((4:ℝ) • x) v w).symm

/-- The unsigned pair `z♯(x) = (g_o(4x),4k_o(4x))` is complete maximal vacuum initial data on
`ℝ³`. -/
theorem sharp_space : SpaceData (Sharp.metric Z) (Sharp.second Z) := by
  have hc : Initial.Physical.Constraints Z.g Z.k := fun x =>
    ⟨Z.fields.trace_zero x,(Z.fields.equations x).2,(Z.fields.equations x).1⟩
  have hs : ContDiff ℝ ∞ fun x : X => (4:ℝ) • x := contDiff_const_smul _
  have h := (Strategy.NormalGraph.spaceData_iff (G := scaleH Z.g) (K := scaleK 1 Z.k)
    (Z.fields.g_smooth.comp hs) ((Z.fields.k_smooth.comp hs).const_smul _)
      fun x => Z.fields.elliptic _).mpr (Initial.Physical.constraints hc)
  rw [second_scaled] at h
  exact h

theorem sharp_valid : Sharp.Valid Z false :=
  ⟨(sharp_space Z).metric,(sharp_space Z).complete,(sharp_space Z).regular,
    (sharp_space Z).symmetric,(sharp_space Z).constraints⟩

/-- `P_j(ℝ³,z♯)` for the unsigned pair `z♯(x) = (g_o(4x),4k_o(4x))`. -/
def sharpSize (j : ℕ) : ℝ≥0∞ := (sharp_valid Z).datum.P j

/-- The metric and the second form of `z♯`, in this order. -/
theorem sharp_datum (x : X) :
    (sharp_valid Z).datum.g x = metricField Z.g ((4:ℝ) • x) ∧
      (sharp_valid Z).datum.k x = (4:ℝ) • metricField Z.k ((4:ℝ) • x) := ⟨rfl,rfl⟩

variable {Z} {p : Parameters A} {P : InputChoices p} {q : SignedNumbers} (Y : SignedDatum A q)
    (h : Y.Prepared P)

theorem sign_modulus : |Y.sign.val| = 1 := by
  rcases Y.sign.property with h | h <;> rw [h] <;> norm_num

/-- The sizes of the normalized cap `(g_o(4x),4qk_o(4x))` are finite and equal to `P_j(ℝ³,z♯)`. -/
theorem cap_size (j : ℕ) : (Y.prepared h).space.datum.P j < ⊤ ∧
    (Y.prepared h).space.datum.P j = sharpSize Y.datum j := by
  obtain ⟨h₁,h₂⟩ := Y.forward_cap h
  refine ⟨(Y.prepared h).intrinsic_finite j,?_⟩
  exact size_of_isometry (sharp_valid Y.datum).datum (Y.prepared h).space.datum
    (Diffeomorph.refl S₃ X ∞) (sign_modulus Y) ((Terminal.induced_refl _).trans h₁)
      ((Terminal.induced_refl _).trans h₂) j

/-- On every selected product `P_j(Σ₀) = P_j(ℝ³,z♯)`, where `P_j(Σ₀)` is the intrinsic size of the
initial leaf with its induced metric and second form. -/
theorem product_size {N : BufferNumbers} {S : ℝ} (R : SelectedProduct.{u} N (Y.prepared h) S)
    (j : ℕ) : R.development.leafSize ⟨0,(interval R.positive).zero⟩ j = sharpSize Y.datum j :=
  size_of_isometry (sharp_valid Y.datum).datum (R.development.datum ⟨0,(interval R.positive).zero⟩)
    R.development.initialMap (sign_modulus Y)
      (R.development.initial_pullback.1.trans (Y.forward_cap h).1)
      (R.development.initial_pullback.2.trans (Y.forward_cap h).2) j

end Cap

end Curvature.LowReference.SignedInput
