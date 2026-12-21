import Curvature.Green.Energy.Local
import Curvature.Green.Energy.Chain
import Curvature.Green.Energy.Parts

/-!
# Compact tests and the energy space for the Green inverse

Definition `st:green:conventions` (6) and `st:green:standing`.
The standing hypothesis is exactly `Hilbert.ManifoldEnergy.SobolevBound`.
All differential identities are for the cotangent metric. Density,
weak differentiability, integration by parts and the bounds use
one space and the original Sobolev constant.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Green.Energy

open Harmonic (X volumeMeasure)
open Hilbert Hilbert.ManifoldEnergy

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M]

theorem test_compact_covector (t : tests M) : CompactCovector (mvfderiv I t.val) := by
  constructor
  · intro χ hχ i
    have hc : ContDiffOn ℝ ∞ (t.val ∘ χ.symm) χ.target :=
      contMDiffOn_iff_contDiffOn.mp ((smooth t).comp_contMDiffOn
        (contMDiffOn_symm_of_mem_maximalAtlas hχ))
    apply ((hc.fderiv_of_isOpen χ.open_target (m := ∞) (by simp)).clm_apply
      (contDiffOn_const (c := Sobolev.axis i))).congr
    intro y hy
    have he := mfderiv_comp y ((smooth t).mdifferentiable (by simp) (χ.symm y))
      ((contMDiffAt_symm_of_mem_maximalAtlas hχ hy).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at he
    rw [he]
    rfl
  · apply (show IsCompact (tsupport t.val) from compact t).of_isClosed_subset isClosed_closure
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra hn
    have he := notMem_tsupport_iff_eventuallyEq.mp hn
    exact hx ((he.mfderiv_eq («I» := I) (I' := 𝓘(ℝ,ℝ))).trans
      (mvfderiv_const («I» := I) (0:ℝ)))

variable [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] [T2Space M] {g : BilinearField I M}
    {hg : IsRiemannian I g} {S : ℝ}

theorem test_h1loc (hg : IsRiemannian I g) (t : tests M) {O : Set M} (ho : IsOpen O) :
    HasH1Loc hg O t.val (mvfderiv I t.val) := by
  letI : IsLocallyFiniteMeasure (volumeMeasure hg) :=
    (hg.toSmoothMetric.volumeMeasure_properties _).1
  have hv : LocalLp (volumeMeasure hg) O 2 t.val :=
    LocalLp.of_memLp ((smooth t).continuous.memLp_of_hasCompactSupport (compact t))
  have hd (χ : OpenPartialHomeomorph M X) (hχ : χ ∈ maximalAtlas I ∞ M) (i : Fin 3) :
      Sobolev.HasWeakDeriv volume ⟨χ.target,χ.open_target⟩ [Sobolev.axis i] (t.val ∘ χ.symm)
        (fun y => Green.entries χ (mvfderiv I t.val) y i) :=
    (weak_test hg (frame hg) hχ t i).congr EventuallyEq.rfl
      (.of_forall fun _ => evaluate_d hg (frame hg) t.val _ _)
  have hq : CovectorLocalLp hg O 2 (mvfderiv I t.val) :=
    ⟨LocalLp.of_memLp (test_mem t hg),fun _ hχ _ i => (hd _ hχ i).target.aestronglyMeasurable⟩
  exact ⟨⟨ho,hv.mono_exponent (by norm_num),hq.mono_exponent (by norm_num),
    fun _ hχ _ => hd _ hχ⟩,hv,hq⟩

theorem identification (h : SobolevBound hg S) :
    CompleteSpace (Space h) ∧ DenseRange (test h) ∧
      ∀ u : Space h, HasH1Loc hg univ (⇑u.value) (covector u) ∧
      ‖u‖ = (eLpNorm (covectorLength g (covector u)) 2 (volumeMeasure hg)).toReal ∧
      ‖u.value‖ ≤ S * ‖u‖ ∧
      ∀ q : Covector M, CompactCovector q →
        (∫ x, pair g (covector u) q x ∂volumeMeasure hg) =
          -(∫ x, u.value x * delta hg q x ∂volumeMeasure hg) :=
  ⟨inferInstance,test_dense h,fun u =>
    ⟨hasH1Loc u isOpen_univ,norm_eq u,u.sobolev,fun _ hq => (parts h u hq).2.2⟩⟩

end Curvature.Green.Energy
