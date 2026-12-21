import Curvature.Registration.Crossing.Compare.Orientation
import Curvature.Registration.Crossing.Map
import Curvature.Registration.CapStart.Tilt

/-!
# Strict neighbourhood bounds at the comparison cap

Step 4 of `sc:registration:crossing-cap`. The bound on the normal
speed uses the old registration. The strict tilt inequalities use
the new comparison, whose value and differential coincide with the
old ones along the cap. No isometry below the cut is assumed for
the old registration.
-/

open Filter Module Set IsManifold Manifold
open scoped Matrix.Norms.L2Operator Manifold ContDiff Topology
noncomputable section

namespace Curvature.Registration

open Harmonic (X)
open Temporal (Leaf Model)
open Sobolev (axis)
open Einstein (spacetime spacePart)

local notation "S" => 𝓘(ℝ,X)
local notation "B" => 𝓘(ℝ,Einstein.X)

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M}
    {J : Time.Domain} {t : M → ℝ} {Y : M → Einstein.X}
    {L : ∀ p : M, TangentSpace I p →L[ℝ] Einstein.X}
    {G : Einstein.X → Chart.Form Einstein.X} {N₀ : Einstein.X → Einstein.X}
    {U₁ Q : Set Einstein.X} {p a : M} {Γ C : ℝ} {V : Set Einstein.X}

namespace Crossing

local notation "A" => 𝓘(ℝ,Model)
variable {b T Cb : ℝ} {R : ℝ → ℝ} {ψ : Model → M} {ψb : X → M}
    {W : Set M} {e : OpenPartialHomeomorph M Model} {y : Einstein.X}

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [TopologicalSpace N] [ChartedSpace X N]
    [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N]
    [ConnectedSpace N] [IsManifold S ∞ N]
    {F : ℝ × N → M} {γ : BilinearField S N}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    (h : Physical I g J t F 0 T γ)

    {D : Gauge.Map} {δ : ℝ}

include h

theorem normal_speed_continuous (hY : ContMDiff I B ∞ Y) :
    Continuous (fun p => ‖mvfderiv I (spatial Y) p (normalVelocity I g t p)‖) := by
  have hc : Continuous (fun p => lapse I g t p • spaceProjection (pushedNormal I g t Y p)) :=
    h.space.slab.lapse_continuous.smul
      (spaceProjection.continuous.comp (h.pushedNormal_continuous hY))
  apply hc.norm.congr
  intro p
  rw [normalVelocity,map_smul,spatial_deriv hY]
  rfl

theorem normal_speed_bound (hp : ClosedData I g t Y L G N₀ U₁ Q Γ C p) :
    ‖mvfderiv I (spatial Y) p (normalVelocity I g t p)‖ ≤ C := by
  have hn : g p (normalVelocity I g t p) (normalVelocity I g t p) ≤ 0 := by
    rw [normalVelocity,map_smul (g p),smul_apply,map_smul,smul_eq_mul,smul_eq_mul,
      h.space.slab.unit,← mul_assoc,← sq,mul_neg_one]
    exact neg_nonpos.mpr (sq_nonneg _)
  have he := hp.speed_abs h _ hn
  rwa [h.space.slab.metric.normalVelocity_clock (h.space.slab.timelike _),abs_one,mul_one] at he

theorem margins (Hc : CommonInverse I t Y U₁ b T R ψ ψb W e)
    (hD : Gauge.Comparison (O e) b (R b) (g₁ I g e) (g₂ Y G e) Cb D δ)
    (hY : ContMDiff I B ∞ Y) (hG : ContinuousOn G V) (hV : U₁ ⊆ V) (hN : ContinuousOn N₀ U₁)
    (hΓ : Γ ≤ 4) (hCD : C < Cb)
    (hcap : ∀ x ∈ Metric.closedBall (0:X) (R b), ClosedData I g t Y L G N₀ U₁ Q Γ C (ψb x)) :
    ∃ C' : ℝ, C < C' ∧ C' < Cb ∧ ∃ W' : Set M, IsOpen W' ∧
      (∀ x ∈ Metric.closedBall (0:X) (R b), ψb x ∈ W') ∧ W' ⊆ Zdomain e D ∧
      ∀ p ∈ W', tilt I g t (Z t Y e D) G N₀ p ∈ Ioo 0 5 ∧
        ‖mvfderiv I (spatial Y) p (normalVelocity I g t p)‖ < C' := by
  obtain ⟨C',hCC',hC'⟩ := exists_between hCD
  let V₁ := Zdomain e D ∩ tilt I g t (Z t Y e D) G N₀ ⁻¹' Ioo 0 5
  let V₂ := {p | ‖mvfderiv I (spatial Y) p (normalVelocity I g t p)‖ < C'}
  have hc := h.tilt_continuous hG hV hN (fun _ hp => Z_germ_on Hc hD hp)
    (fun _ hp => (Z_image_on Hc hD hp).1)
  have ho : IsOpen V₁ := hc.isOpen_inter_preimage (Zdomain_open e D) isOpen_Ioo
  have ho' : IsOpen V₂ := isOpen_lt (normal_speed_continuous h hY) continuous_const
  refine ⟨C',hCC',hC',V₁ ∩ V₂,ho.inter ho',?_,fun _ hp => hp.1.1,fun _ hp => ⟨hp.1.2,hp.2⟩⟩
  intro x hx
  have hp := hcap x hx
  obtain ⟨hz,he,hd⟩ := Z_cap Hc hD hx
  refine ⟨⟨hz,?_⟩,(normal_speed_bound h hp).trans_lt hCC'⟩
  have heq : tilt I g t (Z t Y e D) G N₀ (ψb x) = tilt I g t Y G N₀ (ψb x) := by
    rw [tilt,pushedNormal,he,hd]
    rfl
  rw [mem_preimage,heq]
  exact ⟨h.tilt_pos hp.r1,hp.tilt.trans_lt (hΓ.trans_lt (by norm_num))⟩

end Crossing
end Curvature.Registration
