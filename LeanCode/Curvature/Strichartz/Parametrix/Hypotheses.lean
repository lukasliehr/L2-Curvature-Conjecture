import Curvature.Connection.KEvolution.Hessian
import Curvature.Strichartz.Parametrix.Setting

/-!
# The named hypotheses of the energy bridge

Definition `st:strichartz-energy-bridge:inputs`. Each hypothesis on a framed maximal slab with a
phase of sign `σ` is a separate predicate with finite nonnegative constants. Spectral data are
annular classes, unverified norms take values in `[0,∞]`, and the conditional energy bounds are
required only if the norms on the right are finite. Suprema over times are pointwise.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal NNReal Manifold Topology
noncomputable section

namespace Curvature.Strichartz

open Angular (Sphere σ)
open Harmonic (X)
open Restart.Completed.Annular (phaseIntegral)
open Sobolev (Domain)
open Temporal (Leaf inclusion)

local notation "A₄" => 𝓡∂ 4

/-- The norm of `L²(dξ)`. -/
def spectralNorm (f : Domain 3 → ℂ) : ℝ≥0∞ := eLpNorm f 2 volume

/-- The product `λ^m f`. -/
def radialPower (m : ℕ) (f : Domain 3 → ℂ) (ξ : Domain 3) : ℂ := (‖ξ‖:ℂ) ^ m * f ξ

section Hessian

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    [IsManifold I ∞ M] [NormedAddCommGroup F] [NormedSpace ℝ F] {g : BilinearField I M}
    {t : M → ℝ} (C : Connection.Setting I g t)

/-- The entries `∇²φ(e_i,e_k) = e_i(e_k φ) - Γ^l_{ik} e_l φ` of the leaf Hessian. -/
def hessianD (φ : M → F) (p : M) : PiLp 2 fun _ : Fin 3 × Fin 3 => F :=
  WithLp.toLp 2 fun a => secondD C φ p a - ∑ l, Gamma C a.1 a.2 l p • partialD C φ l.succ p

/-- The entries are those of the Hessian of the induced metric on every leaf. -/
theorem hessianD_leaf {K N : Type*} [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
    {J : ModelWithCorners ℝ X K} [IsManifold J ∞ N] {s : ℝ} {j : N → M}
    (L : Connection.Level I J t s j) {φ : M → ℝ} (hφ : SmoothScalar I φ) (p : N) (i k : Fin 3) :
    Connection.hessian (C.spatial L).toSmoothMetric (φ ∘ j) p (C.leafE J j i p)
      (C.leafE J j k p) = hessianD C φ (j p) (i,k) := (C.spatialHessian_eq L hφ i k p).symm

end Hessian

universe w

variable {M : Type w} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {g : BilinearField A₄ M} {J : Time.Domain} {t : M → ℝ} {a b : ℝ}
    {o : DivCurl.TimeOrientation A₄ g} [∀ s : J, ChartedSpace X (Leaf J t s)]
    [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)] (h : Atoms.FramedSlab g J t a b o)
    {σ : ℝ} {u : M × Sphere → ℝ}

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
include h in
theorem initial_mem : a ∈ J.carrier := h.slab.interval ▸ left_mem_Icc.mpr h.slab.lt.le

namespace Inputs

/-- (Amp). The null lapse lies between `C_b⁻¹` and `C_b`. -/
def Amp (U : Phase A₄ g t σ u) (Cb : ℝ≥0) : Prop :=
  1 ≤ Cb ∧ ∀ p θ, U.b p θ ∈ Icc (Cb:ℝ)⁻¹ Cb

/-- (Disp). The dispersive kernel bound at two different times. -/
def Disp (t : M → ℝ) (u : M × Sphere → ℝ) (CD : ℝ≥0) : Prop :=
  ∀ x y : M, t x ≠ t y → ∀ Λ : ℝ, 1 ≤ Λ →
    ∫ θ, 1 / (1 + Λ ^ 2 * (u (y,θ) - u (x,θ)) ^ 2) ∂Angular.σ ≤ CD / (Λ * |t x - t y|)

/-- The first norm of the initial data, `‖∇φ(t₀)‖₂ + ‖Tφ(t₀)‖₂`. -/
def firstData (φ : M → ℂ) : ℝ≥0∞ :=
  leafNorm h 2 ⟨a,initial_mem h⟩ (spatialD h.setting φ) +
    leafNorm h 2 ⟨a,initial_mem h⟩ (partialD h.setting φ 0)

/-- The second norm of the initial data, `‖∇²φ(t₀)‖₂ + ‖∇(Tφ)(t₀)‖₂`. -/
def secondData (φ : M → ℂ) : ℝ≥0∞ :=
  leafNorm h 2 ⟨a,initial_mem h⟩ (hessianD h.setting φ) +
    leafNorm h 2 ⟨a,initial_mem h⟩ (spatialD h.setting (partialD h.setting φ 0))

/-- (I1). -/
def I1 (u : M × Sphere → ℝ) (CI : ℝ≥0) : Prop := ∀ f, Annular f →
  firstData h (wave u f) ≤ CI * spectralNorm (radialPower 1 f)

/-- (I2). -/
def I2 (u : M × Sphere → ℝ) (CI2 : ℝ≥0) : Prop := ∀ f, Annular f →
  secondData h (wave u f) ≤ CI2 * spectralNorm (radialPower 2 f)

/-- (Er1). -/
def Er1 (u : M × Sphere → ℝ) (K₁ : ℝ≥0) : Prop := ∀ f, Annular f →
  spaceNorm h 2 (boxD h.setting (wave u f)) ≤ K₁ * spectralNorm (radialPower 1 f)

/-- (Er2). -/
def Er2 (u : M × Sphere → ℝ) (K₂ : ℝ≥0) : Prop := ∀ f, Annular f →
  spaceNorm h 2 (spatialD h.setting (boxD h.setting (wave u f))) ≤
    K₂ * spectralNorm (radialPower 2 f)

/-- (En1). The first energy bound, required if the initial and source norms are finite. -/
def En1 (u : M × Sphere → ℝ) (CE : ℝ≥0) : Prop := ∀ f, Annular f →
  firstData h (wave u f) + spaceNorm h 2 (boxD h.setting (wave u f)) ≠ ⊤ →
    ∀ s : J, leafNorm h 2 s (fullD h.setting (wave u f)) ≤
      CE * (firstData h (wave u f) + spaceNorm h 2 (boxD h.setting (wave u f)))

/-- The right side of (En2). For `ε_Y = 0` the last term is absent. -/
def secondEnergy (εY : ℝ≥0) (φ : M → ℂ) : ℝ≥0∞ :=
  secondData h φ + leafNorm h 2 ⟨a,initial_mem h⟩ (spatialD h.setting φ) +
    spaceNorm h 2 (spatialD h.setting (boxD h.setting φ)) + εY * spaceNorm h 2 (boxD h.setting φ)

/-- (En2). The second energy bound, required if the initial and source norms are finite. -/
def En2 (u : M × Sphere → ℝ) (CY εY : ℝ≥0) : Prop := εY ≤ 1 ∧ ∀ f, Annular f →
  secondEnergy h εY (wave u f) ≠ ⊤ → ∀ s : J,
    leafNorm h 2 s (secondD h.setting (wave u f)) ≤ CY * secondEnergy h εY (wave u f)

/-- The supremum `C_H` of the norms of `H_{ik}` on all sections. -/
def hessianTrace (U : Phase A₄ g t σ u) : ℝ≥0∞ := ⨆ (i : Fin 3) (k : Fin 3) (s : J) (θ : Sphere)
  (v : ℝ), eLpNorm (fun p => frameH h.setting u i k (p,θ)) 2 (U.sectionArea h θ s v)

/-- (Ht). -/
def Ht (U : Phase A₄ g t σ u) : Prop := hessianTrace h U < ⊤

/-- (H4). -/
def H4 (U : Phase A₄ g t σ u) (C₄ : ℝ≥0) : Prop := ∀ (i k : Fin 3) (θ : Sphere) (v : ℝ),
  eLpNorm (fun p => frameH h.setting u i k (p,θ)) 4 (U.faceMeasure h θ v) ≤ C₄

/-- (E1). -/
def E1 (u : M × Sphere → ℝ) (CE1 : ℝ≥0) : Prop := ∀ f, Annular f → ∀ (α : Fin 4) (s : J),
  leafNorm h 2 s (phaseIntegral u (fun x => (frameD h.setting u α x : ℂ)) f) ≤
    CE1 * spectralNorm f

/-- (E2). -/
def E2 (u : M × Sphere → ℝ) (CE2 : ℝ≥0) : Prop := ∀ (i k : Fin 3) (j : ℕ) (f : Domain 3 → ℂ),
  Annular f → (∀ᵐ ξ, ‖ξ‖ ∉ Icc ((2:ℝ) ^ ((j:ℤ)-2)) (2 ^ ((j:ℤ)+2)) → f ξ = 0) → ∀ s : J,
    leafNorm h 2 s (phaseIntegral u (fun x => (frameD h.setting u i.succ x : ℂ) *
      (frameD h.setting u k.succ x : ℂ)) f) ≤ CE2 * spectralNorm f

/-- The trace hypothesis bounds the norm of every entry on every section by `C_H`. -/
theorem Ht.bound {U : Phase A₄ g t σ u} (H : Ht h U) (i k : Fin 3) (s : J) (θ : Sphere) (v : ℝ) :
    eLpNorm (fun p => frameH h.setting u i k (p,θ)) 2 (U.sectionArea h θ s v) ≤
      (hessianTrace h U).toNNReal := by
  rw [ENNReal.coe_toNNReal H.ne]
  exact le_iSup_of_le i (le_iSup_of_le k (le_iSup_of_le s (le_iSup_of_le θ
    (le_iSup_of_le v le_rfl))))

/-- A common bound for the entries on all sections gives the trace hypothesis. -/
theorem Ht.of_bound {U : Phase A₄ g t σ u} {K : ℝ≥0} (H : ∀ (i k : Fin 3) (s : J) (θ : Sphere)
    (v : ℝ), eLpNorm (fun p => frameH h.setting u i k (p,θ)) 2 (U.sectionArea h θ s v) ≤ K) :
    Ht h U ∧ hessianTrace h U ≤ K := by
  have he : hessianTrace h U ≤ K := iSup_le fun i => iSup_le fun k => iSup_le fun s =>
    iSup_le fun θ => iSup_le fun v => H i k s θ v
  exact ⟨he.trans_lt ENNReal.coe_lt_top,he⟩

end Inputs
end Curvature.Strichartz
