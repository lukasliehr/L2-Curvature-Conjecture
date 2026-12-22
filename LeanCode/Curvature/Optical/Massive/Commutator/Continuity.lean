import Curvature.Optical.Massive.Commutator.Weak

/-!
# Continuity of the distributional commutator on the test space

Each generated action remains continuous after inserting any smooth
scalar coefficient. The product rule proves stability of this property
under differentiation without any estimate near the excluded time caps.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal ContDiff Topology InnerProductSpace Manifold Distributions
noncomputable section

namespace Curvature.Optical.Massive.Commutator.Weak

open Sharp (X openSlab)
open CutTrace (Base Pair)

variable {s : ℝ} {W V : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "U" => ClosedData.cylinder 0 s X
local notation "dt" => SectionCurl.Commutator.T

def Regular (F : Action s W) : Prop :=
  ∀ (m : Base → ℝ) (hm : ContDiffOn ℝ ∞ m U), Continuous (scalar hm F)

theorem ordinary_regular {u : Base → W} (hu : LocallyIntegrableOn u (openSlab s) volume) :
    Regular (ordinary hu) := by
  intro m hm
  let L : ℝ →L[ℝ] W →L[ℝ] W := ContinuousLinearMap.lsmul ℝ ℝ
  let T : Test s →L[ℝ] W := TestFunction.integralAgainstBilinCLM L volume (fun x => m x • u x)
  have he : LocallyIntegrableOn (fun x => m x • u x) (openSlab s) volume :=
    LocallyIntegrableOn.continuousOn_smul (openSlab s).isOpen.isLocallyClosed hu
      (hm.mono subset).continuousOn
  have hh : ⇑(scalar hm (ordinary hu)) = T := by
    funext φ
    rw [scalar_apply]
    change (∫ x, mulTest hm φ x • u x) =
      TestFunction.integralAgainstBilinCLM L volume (fun x => m x • u x) φ
    rw [TestFunction.integralAgainstBilinCLM_eq_integral he]
    change _ = ∫ x, φ x • m x • u x
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ openSlab s
    · rw [mulTest_apply hm φ hx, mul_comm, mul_smul]
    rw [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport φ from fun h =>
      hx (φ.tsupport_subset h)),image_eq_zero_of_notMem_tsupport
        (show x ∉ tsupport (mulTest hm φ) from fun h => hx ((mulTest hm φ).tsupport_subset h)),
      zero_smul,zero_smul]
  rw [hh]
  exact T.continuous

variable {F G : Action s W}

theorem Regular.continuous (h : Regular F) : Continuous F := by
  have he : scalar (contDiffOn_const (c := (1:ℝ))) F = F := by
    apply LinearMap.ext
    intro φ
    rw [scalar_apply]
    apply congrArg F
    exact test_ext fun x hx => (mulTest_apply _ _ hx).trans (one_mul _)
  rw [← he]
  exact h _ _

theorem Regular.multiply (h : Regular F) {m : Base → ℝ} (hm : ContDiffOn ℝ ∞ m U) :
    Regular (scalar hm F) := by
  intro n hn
  have he : scalar hn (scalar hm F) = scalar (hm.mul hn) F := by
    apply LinearMap.ext
    intro φ
    simp only [scalar_apply]
    apply congrArg F
    refine test_ext fun x hx => ?_
    rw [mulTest_apply _ _ hx, mulTest_apply _ _ hx, mulTest_apply _ _ hx, mul_assoc]
  rw [he]
  exact h _ _

theorem Regular.add (h : Regular F) (k : Regular G) : Regular (F+G) :=
  fun _ hm => (h _ hm).add (k _ hm)

theorem Regular.apply (h : Regular F) (A : W →L[ℝ] V) : Regular (post A F) :=
  fun _ hm => A.continuous.comp (h _ hm)

theorem Regular.diff (h : Regular F) (hs : 0 < s) (v : Base) : Regular (derivative v F) := by
  intro m hm
  rw [eq_sub_of_add_eq (leibniz hs hm v F).symm]
  have hc : Continuous (derivative v (scalar hm F)) :=
    ((h _ hm).comp (TestFunction.lineDerivCLM ℝ v : Test s →L[ℝ] Test s).continuous).neg
  exact hc.sub (h _ _)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (H : Hodge.Setting s E M) (S : W →L[ℝ] W)

theorem regular_row (h : Regular F) (i : Pair) : Regular (row H S i F) := by
  rw [row,Fin.sum_univ_two]
  exact (((h.diff H.d.lt _).multiply _).add ((h.diff H.d.lt _).multiply _)).add
    ((h.apply S).multiply _)

theorem regular_grad (h : Regular F) : Regular (grad H S F) := by
  intro m hm
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => W)).comp
    (continuous_pi fun i => regular_row H S h i m hm)

theorem continuous_commutator {u : Base → W} (hu : LocallyIntegrableOn u (openSlab s) volume) :
    Continuous (derivative dt (grad H S (ordinary hu)) -
      grad H S (derivative dt (ordinary hu))) := by
  have h := ordinary_regular hu
  exact ((regular_grad H S h).diff H.d.lt _).continuous.sub
    (regular_grad H S (h.diff H.d.lt _)).continuous

end Curvature.Optical.Massive.Commutator.Weak
