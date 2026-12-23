import Curvature.Connection.Temporal.ChartOperator
import Curvature.Coulomb.Initial.ChartData
import Curvature.Coulomb.Initial.TemporalBound.Lengths

/-!
# Arrays on one leaf of a vacuum normal chart

For `st:fd038-2:initial-connection`. The frame derivatives of a smooth array on the slab are the
derivatives of its restriction to the leaf in the direction of the columns of the frame. The sizes
of the first and second derivatives of the array are square sums over the entries. The leaf
Laplacian of an entry gives the weak chart equation.
-/

open Filter MeasureTheory Module Set Manifold IsManifold Matrix
open scoped ENNReal ContDiff Manifold Topology Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb.Initial.TemporalBound

open Harmonic (X)
open Bel (ChartSmooth)
open Connection
open Connection.Temporal (VacuumChart SlabFrame ProductChart leaf_smooth space_eq)
open Connection.Temporal.VacuumChart (setting)
open Elliptic.ReferenceChart (classicalD classicalD_smooth Orthonormal)
open Optical
open Optical.NormalData (Event)
open Optical.NormalizedPhase.Interval (incl)
open Sobolev (classicalGradient axis)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "Mat₃" => Matrix (Fin 3) (Fin 3) ℝ

section Sums

variable {ι : Type*} [Fintype ι]

theorem root_sum {a : ℝ} {b : ι → ℝ} (ha : 0 ≤ a) (hb : ∀ k, 0 ≤ b k)
    (h : a ^ 2 = ∑ k, b k ^ 2) : (∀ k, b k ≤ a) ∧ a ≤ ∑ k, b k := by
  refine ⟨fun k => (sq_le_sq₀ (hb k) ha).mp ?_,
    (sq_le_sq₀ ha (Finset.sum_nonneg fun k _ => hb k)).mp ?_⟩
  · rw [h]
    exact Finset.single_le_sum (f := fun k => b k ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
  · rw [h]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun k _ => hb k

/-- The norm of an array whose length is at most the sum of the lengths of its parts. -/
theorem array_sum {U W : Type*} [NormedAddCommGroup U] [NormedAddCommGroup W] {F : X → U}
    {G : ι → X → W} {p : ℝ≥0∞} (hp : 1 ≤ p) (hG : ∀ k, AEStronglyMeasurable (G k) volume)
    (h : ∀ x, ‖F x‖ ≤ ∑ k, ‖G k x‖) :
    eLpNorm F p volume ≤ ∑ k, eLpNorm (G k) p volume := by
  have h₁ : eLpNorm F p volume ≤ eLpNorm (∑ k, fun x => ‖G k x‖) p volume := by
    refine eLpNorm_mono_real fun x => ?_
    rw [Finset.sum_apply]
    exact h x
  refine h₁.trans ((eLpNorm_sum_le (fun k _ => (hG k).norm) hp).trans_eq ?_)
  exact Finset.sum_congr rfl fun k _ => eLpNorm_norm _

/-- The gradient of an array over its scalar entries. -/
theorem gradient_sum {F : X → EuclideanSpace ℝ ι} (hF : ∀ k, ContDiff ℝ ∞ fun x => F x k)
    (x : X) : ‖classicalGradient F x‖ ^ 2 =
      ∑ k, ‖classicalGradient (fun y => F y k) x‖ ^ 2 := by
  have hs : ContDiff ℝ ∞ F := (contDiff_piLp 2).mpr hF
  have he (a : Fin 3) (k : ι) : fderiv ℝ F x (axis a) k =
      fderiv ℝ (fun y => F y k) x (axis a) := by
    have h := ((PiLp.proj 2 (fun _ : ι => ℝ) k : EuclideanSpace ℝ ι →L[ℝ] ℝ).hasFDerivAt.comp x
      (hs.differentiable (by simp) x).hasFDerivAt).fderiv
    exact (DFunLike.congr_fun h (axis a)).symm
  have h₁ : ‖classicalGradient F x‖ ^ 2 = ∑ a, ∑ k, (fderiv ℝ F x (axis a) k) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun a _ => EuclideanSpace.real_norm_sq_eq _
  rw [h₁,Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl fun a _ => congrArg (· ^ 2) (he a k)

end Sums

/-- The matrix `e_j^a` of the frame on the leaf t, with `e_j` in column j. -/
def frameMatrix (E : Fin 3 → Event → X) (t : ℝ) (x : X) : Mat₃ :=
  Matrix.of fun a j => E j (t,x) a

variable {V : VacuumChart} {E : Fin 3 → Event → X} (h : SlabFrame V.space E) (r : V.J) (x : X)

include h in
theorem frame_smooth : ContDiff ℝ ∞ (frameMatrix E r) :=
  leaf_smooth (h.chart V.maximal).columns_smooth (V.mem r.property)

include h in
theorem frame_orthonormal : Orthonormal (V.gram r) (frameMatrix E r) :=
  Elliptic.ScalarChart.orthonormal_iff.mpr fun x =>
    (h.chart V.maximal).columns_ortho (V.mem r.property x)

variable {f : Event → ℝ} (hf : ChartSmooth V.space.slab f)
include hf

/-- The frame derivative on a leaf. -/
theorem leaf_d (i : Fin 3) : (setting h).d (f ∘ incl) (r,x) i =
    classicalD (frameMatrix E r) (fun y => f (r.val,y)) x i :=
  ((h.chart V.maximal).d_eq hf (r,x) i).trans
    (space_eq hf (V.mem r.property) x (E i (r.val,x))).symm

/-- The second frame derivative on a leaf, with the last derivative in the first index. -/
theorem leaf_dd (i j : Fin 3) :
    (setting h).d (fun q => (setting h).d (f ∘ incl) q j) (r,x) i =
      classicalD (frameMatrix E r) (classicalD (frameMatrix E r) fun y => f (r.val,y)) x i j := by
  let P := h.chart V.maximal
  let w : Event → ℝ := fun z => fderivWithin ℝ f V.space.slab z ((0:ℝ),E j z)
  have hw : ChartSmooth V.space.slab w :=
    hf.along P.unique ((ChartSmooth.const _).pair (P.smooth_frame j))
  have he : (fun q => (setting h).d (f ∘ incl) q j) = w ∘ incl := funext fun q => P.d_eq hf q j
  have hu : (fun y => w (r.val,y)) =
      fun y => classicalD (frameMatrix E r) (fun y => f (r.val,y)) y j :=
    funext fun y => (space_eq hf (V.mem r.property) y (E j (r.val,y))).symm
  rw [he,leaf_d h r x hw i,hu]
  have hG : ContDiff ℝ ∞ (classicalD (frameMatrix E r) fun y => f (r.val,y)) :=
    classicalD_smooth (frame_smooth h r) (leaf_smooth hf (V.mem r.property))
  exact DFunLike.congr_fun ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) j : X →L[ℝ] ℝ).hasFDerivAt.comp x
    (hG.differentiable (by simp) x).hasFDerivAt).fderiv (E i (r.val,x))

/-- The leaf Laplacian of a smooth function of the slab gives the weak chart equation. -/
theorem leaf_weak (hg : Elliptic.ScalarChart.Metric (V.gram r)) :
    Elliptic.ScalarChart.Weak (V.gram r) (fun y => f (r.val,y))
      fun x => (setting h).lap (f ∘ incl) (r,x) := by
  let P := h.chart V.maximal
  have hs := V.mem r.property
  have hu := leaf_smooth hf hs
  have hh {h₁ h₂ : BilinearField 𝓘(ℝ,X) X} (he : h₁ = h₂) (r₁ : IsRiemannian 𝓘(ℝ,X) h₁)
      (r₂ : IsRiemannian 𝓘(ℝ,X) h₂) (w : X → ℝ) :
      Harmonic.laplacian r₁ w = Harmonic.laplacian r₂ w := by
    subst he
    rfl
  refine (congrArg (Elliptic.ScalarChart.Weak (V.gram r) fun y => f (r.val,y))
    (funext fun x => ?_)).mpr (Elliptic.ScalarChart.laplace_tests hg hu).2.2.1
  have h₁ := (P.laplacian_chart hs hf x).1
  rw [P.slice_eq hs (p := ((r,x) : V.J × X)) rfl] at h₁
  exact h₁.trans (congrFun (hh (gram_ambient (V := V) (r := r)).symm _ hg.riemannian _) x)

end Curvature.Coulomb.Initial.TemporalBound
