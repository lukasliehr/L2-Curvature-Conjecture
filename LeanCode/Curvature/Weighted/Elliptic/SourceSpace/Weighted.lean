import Curvature.Weighted.Elliptic.SourceSpace.Central
import Curvature.Weighted.Elliptic.Hilbert

/-!
# The weak-weight source as a Banach space

For `st:a3-jacobi:weaker` take the closed subspace of agreeing
pairs of the order-zero Hilbert space and physical L⁴. This
uses exactly the prescribed partition norm in the first factor.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology Real
noncomputable section

namespace Curvature.Weighted.Elliptic.AtlasData

set_option synthInstance.maxHeartbeats 80000

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    (A : AtlasData hg) (δ : ℝ) {u : M → ℝ}

def reading : SourceReading A.μ (A.Space 0 (δ-2)) ℝ where
  repr := A.toCoreAtlas.repr
  add := A.repr_add hg
  smul := A.repr_smul hg
  ext := A.space_ext (hg := hg)
  subseq := A.subseq hg

abbrev Y := ↥((A.reading δ).graph (fun _ => 1))

theorem y_complete : CompleteSpace (A.Y δ) := inferInstance

def yRepr (x : A.Y δ) : M → ℝ := x.val.snd

theorem y_agree (x : A.Y δ) : A.repr x.val.fst =ᵐ[A.μ] A.yRepr δ x := by
  have hh := (A.reading δ).agree (fun _ => 1) x
  simpa only [one_smul] using! hh

theorem y_norm_of_ae (x : A.Y δ) (h : A.yRepr δ x =ᵐ[A.μ] u) :
    ‖x‖ₑ = A.yNorm δ u := by
  exact ((A.reading δ).norm_eq (fun _ => 1) x).trans
    (congrArg₂ (· + ·) (A.norm_eq_of_ae hg x.val.fst ((A.y_agree δ x).trans h))
      ((Lp.enorm_def x.val.snd).trans (eLpNorm_congr_ae h)))

theorem y_norm (x : A.Y δ) : ‖x‖ₑ = A.yNorm δ (A.yRepr δ x) :=
  A.y_norm_of_ae δ x EventuallyEq.rfl

theorem y_mem_iff :
    A.MemY δ u ↔ ∃ x : A.Y δ, A.yRepr δ x =ᵐ[A.μ] u := by
  constructor
  · intro hu
    obtain ⟨z,hz⟩ := (A.exists_repr hg (by norm_num : 0 ≤ (2:ℕ))).mp hu.1
    have hh : A.repr z =ᵐ[A.μ] fun p => (1:ℝ) * hu.2.toLp u p := by
      simpa only [one_mul] using hz.trans hu.2.coeFn_toLp.symm
    exact ⟨⟨WithLp.toLp 1 (z,hu.2.toLp _),hh⟩,hu.2.coeFn_toLp⟩
  · rintro ⟨x,hx⟩
    exact ⟨(A.exists_repr hg (by norm_num : 0 ≤ (2:ℕ))).mpr
      ⟨_,(A.y_agree δ x).trans hx⟩,(Lp.memLp x.val.snd).ae_eq hx⟩

theorem y_mem (x : A.Y δ) : A.MemY δ (A.yRepr δ x) :=
  (A.y_mem_iff δ).mpr ⟨x,EventuallyEq.rfl⟩

theorem y_ext {x y : A.Y δ} (he : A.yRepr δ x =ᵐ[A.μ] A.yRepr δ y) :
    x = y := (A.reading δ).unique _ he

def toY (hu : A.MemY δ u) : A.Y δ := ((A.y_mem_iff δ).mp hu).choose

theorem y_repr (hu : A.MemY δ u) : A.yRepr δ (A.toY δ hu) =ᵐ[A.μ] u :=
  ((A.y_mem_iff δ).mp hu).choose_spec

theorem y_add (x y : A.Y δ) : A.yRepr δ (x+y) =ᵐ[A.μ] A.yRepr δ x + A.yRepr δ y :=
  Lp.coeFn_add _ _

theorem y_smul (c : ℝ) (x : A.Y δ) : A.yRepr δ (c • x) =ᵐ[A.μ] c • A.yRepr δ x :=
  Lp.coeFn_smul _ _

end Curvature.Weighted.Elliptic.AtlasData
