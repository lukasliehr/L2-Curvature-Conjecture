import Curvature.Analysis.MatrixEstimates
import Curvature.Optical.Slab.Basic
import Curvature.Optical.PreparedInitial.Basic
import Curvature.Angular.Frequency
import Curvature.Parabolic.Path.Spatial
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Numerical bounds and normal-slab data

Definition 29.21 (`st:fd031-1:normal-data`). The universal
constants are fixed before the choice of fields. Matrix values
carry the operator norm on real Euclidean three-space, including
in the spatial first and second derivative norms.
-/

open Filter Set
open scoped Matrix ContDiff Manifold Topology Matrix.Norms.L2Operator RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical

open Angular (Sphere Space)
open Parabolic (spatialDeriv)

structure NormalBounds where
  L : ℝ
  m : ℝ
  M : ℝ
  B₁ : ℝ
  B₂ : ℝ
  K₀ : ℝ
  c₀ : ℝ
  C₀ : ℝ
  A₀ : ℝ
  time_pos : 0 < L
  lower_pos : 0 < m
  ordered : m ≤ M
  first_nonneg : 0 ≤ B₁
  second_nonneg : 0 ≤ B₂
  hessian_nonneg : 0 ≤ K₀
  initial_pos : 0 < c₀
  initial_ordered : c₀ ≤ C₀
  one_le : 1 ≤ A₀

namespace NormalData

abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ
abbrev Sign := Angular.Frequency.Sign
abbrev Seed := Space × Sphere → ℝ
abbrev Family := ℝ × Space × Sphere → ℝ
abbrev Model := Space × Angular.ChartPlane

def plus : Sign := ⟨1,Or.inr rfl⟩
def minus : Sign := ⟨-1,Or.inl rfl⟩

theorem signs (σ : Sign) : σ = plus ∨ σ = minus :=
  σ.property.symm.imp (fun h => Subtype.ext h) (fun h => Subtype.ext h)

def signed (a : Seed) (σ : Sign) : Seed :=
  if σ.val = 1 then a else fun z => -a (z.1,-z.2)

@[simp] theorem signed_plus (a : Seed) : signed a plus = a := if_pos rfl

@[simp] theorem signed_minus (a : Seed) :
    signed a minus = fun z => -a (z.1,-z.2) :=
  if_neg (by norm_num [minus])

def op (A : Mat) : Space →L[ℝ] Space := euclideanOperator A

theorem op_norm (A : Mat) : ‖op A‖ = ‖A‖ := Matrix.l2_opNorm_toEuclideanCLM A

def bilinear (A : Mat) (v w : Space) := ⟪v,op A w⟫

theorem bilinear_eq (A : Mat) (v w : Space) :
    bilinear A v w = v.ofLp ⬝ᵥ A *ᵥ w.ofLp :=
  Matrix.inner_toEuclideanCLM A v w

def DifferentialBound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (K : ℝ) : Prop :=
  ∀ x, ‖fderiv ℝ f x‖ ≤ K

def ChartBounds (a : Seed) (K : ℝ) : Prop :=
  ∀ w : Sphere, ∃ e : Space ≃ₘ[ℝ] PhaseSpace w, ⇑e = phaseMap a w ∧
    DifferentialBound e K ∧ DifferentialBound e.symm K

def Window (L : ℝ) (I : Set ℝ) : Prop :=
  ∃ τ : ℝ, 0 < τ ∧ τ ≤ L ∧ (I = Icc 0 τ ∨ I = Ico 0 τ)

namespace Window
variable {L : ℝ} {I : Set ℝ}

theorem start (h : Window L I) : (0:ℝ) ∈ I := by
  obtain ⟨τ,hτ,_,rfl|rfl⟩ := h
  · exact left_mem_Icc.mpr hτ.le
  · exact left_mem_Ico.mpr hτ

theorem subset (h : Window L I) : I ⊆ Icc 0 L := by
  obtain ⟨τ,_,ht,rfl|rfl⟩ := h
  · exact Icc_subset_Icc_right ht
  · exact Ico_subset_Icc_self.trans (Icc_subset_Icc_right ht)

theorem interval (h : Window L I) : I.OrdConnected := by
  obtain ⟨τ,_,_,rfl|rfl⟩ := h
  · exact ordConnected_Icc
  · exact ordConnected_Ico

theorem nontrivial (h : Window L I) : I.Nontrivial := by
  obtain ⟨τ,hτ,_,rfl|rfl⟩ := h
  · exact ⟨0,left_mem_Icc.mpr hτ.le,τ,right_mem_Icc.mpr hτ.le,hτ.ne⟩
  · exact ⟨0,left_mem_Ico.mpr hτ,τ/2,⟨(half_pos hτ).le,half_lt_self hτ⟩,(half_pos hτ).ne⟩

theorem unique (h : Window L I) : UniqueDiffOn ℝ I := by
  obtain ⟨τ,hτ,_,rfl|rfl⟩ := h
  · exact uniqueDiffOn_Icc hτ
  · exact uniqueDiffOn_Ico _ _

end Window
end NormalData

open NormalData (Seed ChartBounds bilinear)

/-- Total representatives are restricted to the specified closed slab.
The angle variable always belongs to the unit sphere. -/
structure NormalData (B : NormalBounds) where
  n : ℝ × Space → ℝ
  g : ℝ × Space → NormalData.Mat
  a : Seed
  smooth_n : Slab.Smooth (Icc 0 B.L) n
  smooth_g : Slab.Smooth (Icc 0 B.L) g
  lapse : ∀ t ∈ Icc 0 B.L, ∀ x, n (t,x) ∈ Icc B.m B.M
  symmetric : ∀ t ∈ Icc 0 B.L, ∀ x, (g (t,x)).IsSymm
  metric : ∀ t ∈ Icc 0 B.L, ∀ x v,
    B.m * ‖v‖^2 ≤ bilinear (g (t,x)) v v ∧ bilinear (g (t,x)) v v ≤ B.M * ‖v‖^2
  first : ∀ t ∈ Icc 0 B.L, ∀ x,
    max ‖spatialDeriv n (t,x)‖ ‖spatialDeriv g (t,x)‖ ≤ B.B₁
  second : ∀ t ∈ Icc 0 B.L, ∀ x,
    max ‖spatialDeriv (spatialDeriv n) (t,x)‖
      ‖spatialDeriv (spatialDeriv g) (t,x)‖ ≤ B.B₂
  smooth_a : ContMDiff (𝓘(ℝ,Space).prod (𝓡 2)) 𝓘(ℝ,ℝ) ∞ a
  gradient : ∀ w x, ‖Dx a w x‖ ∈ Icc B.c₀ B.C₀
  hessian : ∀ w x, ‖Dxx a w x‖ ≤ B.K₀
  charts : ChartBounds a B.A₀

end Curvature.Optical
