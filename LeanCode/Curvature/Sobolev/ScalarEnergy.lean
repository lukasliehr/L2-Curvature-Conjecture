import Curvature.Sobolev.Homogeneous
import Mathlib.Analysis.Normed.Lp.ProdLp

/-!
# The scalar energy space with the sum norm

Definition `st:fm154-1:energy`. Use the graph of the value and
gradient from the real homogeneous completion. The second projection
recovers the original Hilbert norm, so its graph is closed in the
sum norm. The first projection identifies elements with L⁶ classes.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real
noncomputable section

namespace Curvature.Sobolev

open scoped Homogeneous
open Homogeneous (L6 Gradients Space J)

namespace ScalarEnergy

abbrev Pair := WithLp 1 (L6 ℝ × Gradients ℝ)

def realize : Space ℝ ℝ →L[ℝ] Pair :=
  (WithLp.prodContinuousLinearEquiv 1 ℝ (L6 ℝ) (Gradients ℝ)).symm.toContinuousLinearMap.comp
    ((J ℝ).prod (Homogeneous.gradientClosure ℝ ℝ).subtypeL)

theorem realize_apply (x : Space ℝ ℝ) : realize x = WithLp.toLp 1 (J ℝ x,x.val) := rfl

theorem norm_realize (x : Space ℝ ℝ) : ‖realize x‖ = ‖J ℝ x‖ + ‖x‖ :=
  WithLp.prod_norm_eq_of_L1 _

theorem closed_range : IsClosed (Set.range realize) := by
  have hb : AntilipschitzWith 1 realize := by
    refine AddMonoidHomClass.antilipschitz_of_bound realize fun x => ?_
    rw [NNReal.coe_one,one_mul,norm_realize]
    exact le_add_of_nonneg_left (norm_nonneg _)
  exact hb.isClosed_range realize.uniformContinuous

end ScalarEnergy

def ScalarEnergy : Submodule ℝ ScalarEnergy.Pair := LinearMap.range ScalarEnergy.realize.toLinearMap

namespace ScalarEnergy

theorem closed : IsClosed (ScalarEnergy : Set Pair) := closed_range

instance complete : CompleteSpace ScalarEnergy := closed.isComplete.completeSpace_coe

theorem mem_iff (f : L6 ℝ) (g : Gradients ℝ) :
    WithLp.toLp 1 (f,g) ∈ ScalarEnergy ↔ HasWeakGradient ⊤ f g := by
  constructor
  · rintro ⟨x,hx⟩
    have hf : J ℝ x = f := congrArg WithLp.fst hx
    have hg : x.val = g := congrArg WithLp.snd hx
    rw [← hf,← hg]
    exact Homogeneous.J_weak ℝ x
  · intro h
    obtain ⟨x,hx,hg⟩ := Homogeneous.exists_preimage ℝ f g h
    exact ⟨x,by rw [← hx,← hg]; rfl⟩

def value : ScalarEnergy →L[ℝ] L6 ℝ :=
  (WithLp.fstL 1 ℝ (L6 ℝ) (Gradients ℝ)).comp ScalarEnergy.subtypeL

def gradient : ScalarEnergy →L[ℝ] Gradients ℝ :=
  (WithLp.sndL 1 ℝ (L6 ℝ) (Gradients ℝ)).comp ScalarEnergy.subtypeL

def graph : ScalarEnergy →ₗᵢ[ℝ] Pair := ⟨ScalarEnergy.subtype,fun _ => rfl⟩

theorem graph_apply (u : ScalarEnergy) : graph u = WithLp.toLp 1 (value u,gradient u) := rfl

theorem graph_closed : IsClosed (Set.range graph) := by
  have he : Set.range graph = (ScalarEnergy : Set Pair) := by
    ext z
    exact ⟨by rintro ⟨u,rfl⟩; exact u.property,fun h => ⟨⟨z,h⟩,rfl⟩⟩
  rw [he]
  exact closed

theorem weak (u : ScalarEnergy) : HasWeakGradient ⊤ (value u) (gradient u) :=
  (mem_iff _ _).mp u.property

theorem locallyIntegrable (u : ScalarEnergy) :
    LocallyIntegrable (value u) volume ∧ LocallyIntegrable (gradient u) volume :=
  ⟨(Lp.memLp _).locallyIntegrable (by norm_num),(Lp.memLp _).locallyIntegrable (by norm_num)⟩

theorem gradient_unique {f : L6 ℝ} {g g' : Gradients ℝ}
    (h : HasWeakGradient ⊤ f g) (h' : HasWeakGradient ⊤ f g') : g = g' := by
  apply Lp.ext
  simpa only [TopologicalSpace.Opens.coe_top,Measure.restrict_univ] using h.unique h'

theorem value_injective : Function.Injective value := by
  intro u v he
  have h := weak u
  rw [he] at h
  apply Subtype.ext
  exact (WithLp.equiv _ _).injective (Prod.ext he (gradient_unique h (weak v)))

theorem exists_iff (f : L6 ℝ) :
    (∃ u : ScalarEnergy, value u = f) ↔ ∃ g : Gradients ℝ, HasWeakGradient ⊤ f g := by
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨gradient u,weak u⟩
  · rintro ⟨g,hg⟩
    exact ⟨⟨WithLp.toLp 1 (f,g),(mem_iff f g).mpr hg⟩,rfl⟩

theorem norm_eq (u : ScalarEnergy) : ‖u‖ = ‖value u‖ + ‖gradient u‖ :=
  WithLp.prod_norm_eq_of_L1 u.val

theorem value_le (u : ScalarEnergy) : ‖value u‖ ≤ S₃ * ‖gradient u‖ := by
  obtain ⟨x,hx,hg⟩ := Homogeneous.exists_preimage ℝ _ _ (weak u)
  rw [← hx,← hg]
  exact Homogeneous.J_bound ℝ x

theorem bounds (u : ScalarEnergy) :
    ‖gradient u‖ ≤ ‖u‖ ∧ ‖u‖ ≤ (1 + 4 / √3) * ‖gradient u‖ := by
  rw [norm_eq,add_mul,one_mul,add_comm ‖value u‖]
  exact ⟨le_add_of_nonneg_right (norm_nonneg _),add_le_add le_rfl (value_le u)⟩

end ScalarEnergy
end Curvature.Sobolev
