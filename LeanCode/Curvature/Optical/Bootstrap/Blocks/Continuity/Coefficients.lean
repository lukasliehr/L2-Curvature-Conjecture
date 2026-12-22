import Curvature.Optical.Bootstrap.Blocks.Continuity.Jet

/-!
# Compact test coefficients in the dual equation

For `st:fd112-2:blocks`, polarize the actual graph norm and transfer
the pointwise matrix to the fixed test by its real Hilbert adjoint.
The resulting L² coefficient is continuous in the parameter because
its support stays inside the support of the test.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Massive.MovingForm

open Sharp (X)
open Sharp.Frame (Leaf)
open Sharp.Frame.Leaf (Test)
open scoped Sharp.Frame.Leaf
open Heat.Parameter (Joint)
open Sobolev (L2Class)

attribute [local instance] InnerProductSpace.complexToReal
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 650000

variable {I : Type*} [TopologicalSpace I] {K : ℝ} {r : ℕ}

abbrev MatrixField (r : ℕ) := X → Jet r →L[ℝ] Jet r

variable {A : MatrixField r} (hA : Continuous A)

theorem rows_mem (hA : Continuous A) (f : Test r) :
    MemLp (fun x => A x (jet f x)) 2 volume :=
  (hA.clm_apply (jet_continuous f)).memLp_of_hasCompactSupport
    (HasCompactSupport.intro f.hasCompactSupport (fun x hx => by rw [jet_zero f hx,map_zero]))

def rows (hA : Continuous A) (f : Test r) : L2Class 2 (Jet r) :=
  (rows_mem hA f).toLp _

theorem rows_ae (f : Test r) :
    ⇑(rows hA f) =ᵐ[volume] fun x => A x (jet f x) :=
  (rows_mem hA f).coeFn_toLp

theorem rows_sub (f g : Test r) : rows hA (f-g) = rows hA f - rows hA g := by
  apply Lp.ext
  filter_upwards [rows_ae hA (f-g),rows_ae hA f,rows_ae hA g,Lp.coeFn_sub (rows hA f) (rows hA g)]
    with x hfg hf hg he
  rw [hfg,jet_sub,map_sub,he,Pi.sub_apply,hf,hg]

def normal (A : MatrixField r) : MatrixField r :=
  fun x => (ContinuousLinearMap.adjoint (A x)).comp (A x)

theorem normal_continuous {B : I → MatrixField r} (h : Continuous (Function.uncurry B)) :
    Continuous (fun z : I × X => normal (B z.1) z.2) :=
  (ContinuousLinearMap.adjoint.continuous.comp h).clm_comp h

theorem continuous_normal (hA : Continuous A) : Continuous (normal A) :=
  (ContinuousLinearMap.adjoint.continuous.comp hA).clm_comp hA

theorem pair_rows (f g : Test r) :
    ⟪rows hA f,rows hA g⟫_ℝ = ⟪rows (continuous_normal hA) f,jetClass g⟫_ℝ := by
  rw [L2.inner_def,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [rows_ae hA f,rows_ae hA g,rows_ae (continuous_normal hA) f,jet_ae g]
    with x hf hg hh he
  rw [hf,hg,hh,he,normal,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_left]

variable {P : Leaf K} (hc : Continuous (transform P r))

theorem rows_norm (hc : Continuous (transform P r)) (f : Test r) :
    ‖rows hc f‖ ^ 2 = ‖P.lift f‖ ^ 2 := by
  rw [Sums.square,Graph.lift_energy,P.weighted_integral]
  refine integral_congr_ae ?_
  filter_upwards [rows_ae hc f] with x hx
  rw [hx,transform_energy]

theorem pair_lift (f g : Test r) :
    ⟪P.lift f,P.lift g⟫_ℝ = ⟪rows (continuous_normal hc) f,jetClass g⟫_ℝ := by
  rw [← pair_rows hc]
  have h := rows_norm hc (f-g)
  rw [rows_sub,P.lift_sub,norm_sub_sq_real (P.lift f) (P.lift g),norm_sub_sq_real,rows_norm,rows_norm] at h
  linarith only [h]

variable {L : I → Leaf K} (h : Joint (K := fun _ => K) (M := fun _ => ENNReal.ofReal K) L)

include h in
theorem transform_slice (t : I) (r : ℕ) :
    Continuous (transform (L t) r) := by
  have hh := (transform_continuous h r).comp (continuous_const (y := t) |>.prodMk (continuous_id (X := X)))
  exact hh

def coefficient (f : Test r) (t : I) : L2Class 2 (Jet r) :=
  rows (continuous_normal (transform_slice h t r)) f

theorem coefficient_continuous (f : Test r) : Continuous (coefficient h f) := by
  have hn := normal_continuous (B := fun t => transform (L t) r) (transform_continuous h r)
  refine compact_L2 (f := fun t x => normal (transform (L t) r) x (jet f x))
    (hn.clm_apply ((jet_continuous f).comp continuous_snd)) f.hasCompactSupport ?_ _
    (fun t => rows_ae (continuous_normal (transform_slice h t r)) f)
  intro t x hx
  rw [jet_zero f hx,map_zero]

theorem coefficient_pair (f g : Test r) (t : I) :
    ⟪(L t).lift f,(L t).lift g⟫_ℝ = ⟪coefficient h f t,jetClass g⟫_ℝ :=
  pair_lift (transform_slice h t r) f g

end Curvature.Optical.Massive.MovingForm
