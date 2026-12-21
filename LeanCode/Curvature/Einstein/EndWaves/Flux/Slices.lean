import Curvature.Einstein.EndWaves.Products
import Curvature.Einstein.State.Uniform
import Curvature.Einstein.StateEquation

/-!
# Spatial slices and commuted equations for end waves

Step 4 of `st:fe001-1:waves`. Transfer the exact state equation to
product coordinates. Every commuted component is governed by the
same symmetric blocks, with source estimated by the existing slice
commutator estimate. The metric itself has no L² requirement.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.L2Operator RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein.EndWaves.Flux

open Iteration (Domain Curve Uniform size metricField inSpacetime jets timeJet openSlab)
open Reduction (State E Op A₀ A decode)
open Weighted (JetIndex)
open Sobolev (axis)
open Iteration.Commutator (Slice forcing source)

abbrev Point := GraphFlux.Domain
abbrev filled := Filled.region (by norm_num : (1:ℝ) ≤ 4)

def strip (a : ℝ) : Set Point := Ioo (-(2*a)) (2*a) ×ˢ univ

theorem strip_open (a : ℝ) : IsOpen (strip a) := isOpen_Ioo.prod isOpen_univ

def dir : Fin 4 → Point := Fin.cons (1,0) (fun j => (0,axis j))

@[simp] theorem dir_zero : dir 0 = (1,0) := rfl
@[simp] theorem dir_succ (j : Fin 3) : dir j.succ = (0,axis j) := by simp [dir]

theorem spacetime_dir (i : Fin 4) : spacetime (dir i) = axis i := by
  cases i using Fin.cases with
  | zero => exact spacetime_time
  | succ j => rw [dir_succ, spacetime_space]

def block : Fin 4 → E → Op := Fin.cons A₀ (fun j z => A z j)

@[simp] theorem block_zero : block 0 = A₀ := rfl
@[simp] theorem block_succ (j : Fin 3) (z : E) : block j.succ z = A z j := by simp [block]

theorem block_symm (i : Fin 4) (z : E) : IsSelfAdjoint (block i z) := by
  cases i using Fin.cases with
  | zero => exact Reduction.A₀_symm _
  | succ j => rw [block_succ]; exact Reduction.A_symm _ _

theorem block_smooth (i : Fin 4) : ContDiffOn ℝ ∞ (block i) Reduction.domain := by
  cases i using Fin.cases with
  | zero => exact Reduction.A₀_smooth
  | succ j => simpa only [block,Fin.cons_succ] using Reduction.A_smooth j

variable {a t M T R : ℝ} {p : ℕ} {G : Iteration.Field E} {U Y : Iteration.Field State} {x : Domain}

/-- Transfer a space derivative from the product to its spatial slice. -/
theorem spatial_derivative {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : Iteration.Field V} (hd : DifferentiableAt ℝ (Function.uncurry F) (t,x)) (j : Fin 3) :
    fderiv ℝ (Function.uncurry F) (t,x) (dir j.succ) = fderiv ℝ (F t) x (axis j) := by
  rw [dir_succ]
  exact (DFunLike.congr_fun
    (hd.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)).fderiv (axis j)).symm

/-- Only the order p numerical size is required uniformly over the family. -/
structure Data (a M : ℝ) (p : ℕ) (G : Iteration.Field E) (U : Iteration.Field State) : Prop where
  positive : 0 < a
  order : 2 ≤ p
  one_le : 1 ≤ M
  smooth : ContDiffOn ℝ ∞ (Function.uncurry G) (strip a)
  values : ∀ z ∈ strip a, G z.1 z.2 ∈ Reduction.region filled
  curve : Curve (Icc (-(2*a)) (2*a)) ⊤ U
  bound : ∀ t ∈ Icc (-(2*a)) (2*a), size p (U t) ≤ M
  gradient : ∀ z ∈ strip a, ∀ i, fderiv ℝ (Function.uncurry G) z (dir i) =
    Reduction.row i (U z.1 z.2)
  equation : ∀ z ∈ strip a, fderiv ℝ (Function.uncurry U) z (dir 0) =
    Reduction.B (G z.1 z.2) (U z.1 z.2) (U z.1 z.2) -
      ∑ j : Fin 3, Reduction.P (G z.1 z.2) j (fderiv ℝ (Function.uncurry U) z (dir j.succ))

theorem data {C : ℕ → ℕ → ℝ} {G₀ v₀ : Domain → E}
    (h : Uniform 4 T R C G₀ v₀ G U) (ha : 0 < a) (hat : 2*a < T/2) (hp : 2 ≤ p)
    (hM : 1 ≤ M) (hb : ∀ t ∈ Icc (-(2*a)) (2*a), size p (U t) ≤ M) : Data a M p G U := by
  have H (z : Point) (hz : z ∈ strip a) : spacetime z ∈ openSlab T :=
    Iteration.point_mem_openSlab (by constructor <;> linarith [hz.1.1,hz.1.2]) _
  have he : Function.uncurry G = (entryEquiv 4) ∘ metricField G ∘ spacetime := by
    funext z
    simp [decode, Function.uncurry]
  have hu : Function.uncurry U = inSpacetime U ∘ spacetime := by funext z; simp [Function.uncurry]
  have hU : ContDiffOn ℝ ∞ (inSpacetime U) (openSlab T) := by
    apply (StateEquation.state_smooth (Iteration.isOpen_openSlab T) h.solves.smooth).congr
    intro z hz
    apply Reduction.toJet.injective
    rw [StateEquation.state_jet, h.state z hz]
  refine ⟨ha,hp,hM,?_,?_,h.smooth _ ⟨by linarith, by linarith⟩,hb,?_,?_⟩
  · rw [he]
    exact (entryEquiv 4).contDiff.comp_contDiffOn
      (h.solves.smooth.comp spacetime.contDiff.contDiffOn H)
  · intro z hz
    have hv := h.values (H z hz)
    rw [spacetime_apply, Iteration.metricField_point] at hv
    exact hv
  · intro z hz i
    have hd := (h.solves.smooth.contDiffAt
      ((Iteration.isOpen_openSlab T).mem_nhds (H z hz))).differentiableAt (by simp)
    rw [he, ((entryEquiv 4).hasFDerivAt.comp z
      (hd.hasFDerivAt.comp z spacetime.hasFDerivAt)).fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, spacetime_dir]
    change entryEquiv 4 (Einstein.jet (metricField G) (spacetime z) i) = _
    rw [h.state _ (H z hz), Reduction.toJet_apply, spacetime_apply, Iteration.inSpacetime_point,
      decode, ContinuousLinearEquiv.apply_symm_apply]
  · intro z hz
    have hd := (hU.contDiffAt ((Iteration.isOpen_openSlab T).mem_nhds (H z hz))).differentiableAt
      (by simp)
    have h₁ := (StateEquation.of_jet (by norm_num : (1:ℝ) ≤ 4) (Iteration.isOpen_openSlab T)
      h.solves.smooth h.values h.state (H z hz) (h.reduced _ (H z hz))).2.1
    have h₂ (i) : fderiv ℝ (Function.uncurry U) z (dir i) =
        fderiv ℝ (inSpacetime U) (spacetime z) (axis i) := by
      rw [hu, (hd.hasFDerivAt.comp z spacetime.hasFDerivAt).fderiv,
        ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, spacetime_dir]
    simp only [h₂]
    rw [h₁, StateEquation.P_apply, add_comm, ← sub_eq_add_neg]
    simp only [spacetime_apply, Iteration.metricField_point, Iteration.inSpacetime_point,
      decode, ContinuousLinearEquiv.apply_symm_apply]
    rfl

namespace Data
variable (h : Data a M p G U)
include h

theorem mem (ht : t ∈ Icc (-a) a) (x : Domain) : (t,x) ∈ strip a :=
  ⟨by constructor <;> linarith [h.positive,ht.1,ht.2],trivial⟩

theorem jet_smooth (α : Weighted.Index) :
    ContDiffOn ℝ ∞ (Function.uncurry (jets α U)) (strip a) :=
  ((h.curve.takeJet α).boundedJets.joint (by linarith [h.positive])).mono
    (fun _ hz => ⟨Ioo_subset_Icc_self hz.1,trivial⟩)

theorem slice_smooth (ht : t ∈ Ioo (-(2*a)) (2*a)) : ContDiff ℝ ∞ (G t) :=
  h.smooth.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => ⟨ht,trivial⟩)

def slice (ht : t ∈ Ioo (-(2*a)) (2*a)) : Slice filled where
  G := G t
  V := U t
  Y := U t
  values := fun y => h.values (t,y) ⟨ht,trivial⟩
  smoothG := h.slice_smooth ht
  smoothV := h.curve.smooth (Ioo_subset_Icc_self ht)
  smoothY := h.curve.smooth (Ioo_subset_Icc_self ht)
  gradient := fun y j => by
    have hy : (t,y) ∈ strip a := ⟨ht,trivial⟩
    have hd := (h.smooth.contDiffAt ((strip_open a).mem_nhds hy)).differentiableAt (by simp)
    exact (spatial_derivative hd j).symm.trans (h.gradient _ hy _)

theorem control (ht : t ∈ Ioo (-(2*a)) (2*a)) :
    Iteration.Commutator.Control p M (h.slice ht) := by
  have ht' := Ioo_subset_Icc_self ht
  have hh := (h.curve.size_mono h.order ht').trans (h.bound t ht')
  exact ⟨h.curve.memSobolev p ht', h.curve.memSobolev p ht', hh, fun _ => hh⟩

private theorem time_eq {Y : Iteration.Field State}
    (hd : DifferentiableAt ℝ (Function.uncurry Y) (t,x))
    (ht : t ∈ Ioo (-(2*a)) (2*a)) :
    timeJet (2*a) 1 Y t x = fderiv ℝ (Function.uncurry Y) (t,x) (dir 0) := by
  have H : HasDerivAt (fun s => Y s x) (fderiv ℝ (Function.uncurry Y) (t,x) (1,0)) t :=
    by simpa only [Function.comp_def, Function.uncurry_apply_pair] using
      hd.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
  rw [timeJet, iteratedDerivWithin_one, dir_zero]
  exact H.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc
    (by linarith [h.positive] : -(2*a) < 2*a) t (Ioo_subset_Icc_self ht))

theorem time_source (ht : t ∈ Ioo (-(2*a)) (2*a)) :
    timeJet (2*a) 1 U t = source (h.slice ht) := by
  funext y
  have hy : (t,y) ∈ strip a := ⟨ht,trivial⟩
  have hs : ContDiffOn ℝ ∞ (Function.uncurry U) (strip a) := by
    rw [← show jets 0 U = U from funext fun _ => Mixed.derivs_zero _ _]
    exact h.jet_smooth 0
  have hd := (hs.contDiffAt ((strip_open a).mem_nhds hy)).differentiableAt (by simp)
  rw [h.time_eq hd ht, h.equation _ hy]
  simp only [spatial_derivative hd]
  rfl

omit h in
private theorem expand_forcing (W : Slice filled) (α : Weighted.Index) (x : Domain) :
    forcing α W x = A₀ (W.G x) (Mixed.derivs axis α (source W) x) +
      ∑ j, A (W.G x) j (fderiv ℝ (Mixed.derivs axis α W.Y) x (axis j)) := by
  rw [forcing, map_add, map_sum]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ =>
    Reduction.A₀_P (Reduction.region_subset filled (W.values x)) j _)

theorem commuted (ht : t ∈ Ioo (-(2*a)) (2*a)) (α : Weighted.Index) (x : Domain) :
    (∑ i, block i (G t x) (fderiv ℝ (Function.uncurry (jets α U)) (t,x) (dir i))) =
      forcing α (h.slice ht) x := by
  have hx : (t,x) ∈ strip a := ⟨ht,trivial⟩
  have hd := ((h.jet_smooth α).contDiffAt ((strip_open a).mem_nhds hx)).differentiableAt (by simp)
  have he : timeJet (2*a) 1 (jets α U) t x = jets α (timeJet (2*a) 1 U) t x :=
    (h.curve.jets_timeJet (by linarith [h.positive]) 1 α (Ioo_subset_Icc_self ht) x).symm
  rw [Fin.sum_univ_succ, block_zero, ← h.time_eq hd ht, he]
  simp only [block_succ, spatial_derivative hd]
  rw [expand_forcing]
  simp only [jets, h.time_source ht, slice]

end Data
end Curvature.Einstein.EndWaves.Flux
