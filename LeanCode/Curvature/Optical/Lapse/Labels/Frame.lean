import Curvature.Optical.Lapse.Labels.Basic

/-!
# Derivatives in normal coordinates

Scalar functions and tangent fields on a framed foliation are pulled back to the closed slab
`[0,s] × ℝ³`. Their coordinate derivatives within the slab, taken with the coordinate connection,
are the derivatives with the Levi-Civita connection on pushed vectors. The connection matrices
and the curvature arrays in the pulled-back frame are therefore the original ones.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Lapse.Labels

open Bel (ChartPoint ChartSpace ChartSmooth)
open Chart (Form Lin christoffel)
open Harmonic (X)
open NormalLapse (Patch Rep)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ} {F : ℝ × X → M} {s : ℝ}
    {h₀ : 0 < s} (P : NormalLapse.Product (V := X) I g (Time.Domain.closedInterval h₀) t F)
    {e : ∀ p : M, Basis (Fin 4) ℝ (TangentSpace I p)} {z : ChartPoint}

theorem slab_unique (h₀ : 0 < s) : UniqueDiffOn ℝ (slab s) := ClosedData.unique h₀

include P

section Scalar

variable {φ : M → ℝ}

/-- A smooth function on the manifold is smooth in normal coordinates up to both caps, with the
expected differential. -/
theorem scalar_rep (hφ : SmoothScalar I φ) (hz : z ∈ slab s) :
    ∃ (f : ChartPoint → ℝ) (W : Set ChartPoint), IsOpen W ∧ z ∈ W ∧ ContDiffOn ℝ ∞ f W ∧
      EqOn (fun y => φ (F y)) f (slab s ∩ W) ∧
      ∀ u, fderiv ℝ f z u = mvfderiv I φ (F z) (push I g t F z u) := by
  obtain ⟨R,hR⟩ := P.chart ident ident_mem z.1 hz.1 z.2 (mem_univ _) _
    (mem_extChartAt_source (F (z.1,z.2)))
  obtain ⟨τ,D,hτ⟩ := hφ (F z) (F z) (mem_extChartAt_source _)
  have ha (y : ChartPoint) (hy : y ∈ slab s) (hr : y ∈ R.D) :
      R.f y = extChartAt I (F z) (F y) := R.agrees y.1 hy.1 y.2 (mem_univ _) hr
  have hW : IsOpen (R.D ∩ R.f ⁻¹' D) :=
    R.smooth.continuousOn.isOpen_inter_preimage R.isOpen hτ.isOpen
  have hm : z ∈ R.D ∩ R.f ⁻¹' D := by
    refine ⟨hR,?_⟩
    rw [mem_preimage,ha z hz hR]
    exact hτ.mem
  refine ⟨τ ∘ R.f,_,hW,hm,hτ.smooth.comp (R.smooth.mono inter_subset_left) fun _ h => h.2,?_,?_⟩
  · intro y hy
    have hs := R.maps y.1 hy.1.1 y.2 (mem_univ _) hy.2.1
    have he := ha y hy.1 hy.2.1
    refine (hτ.agrees (F y) hs ?_).symm.trans (congrArg τ he.symm)
    rw [← he]
    exact hy.2.2
  · intro u
    have hd : DifferentiableAt ℝ τ (R.f z) :=
      (hτ.smooth.contDiffAt (hτ.isOpen.mem_nhds hm.2)).differentiableAt (by simp)
    have hf : DifferentiableAt ℝ R.f z :=
      (R.smooth.contDiffAt (R.isOpen.mem_nhds hR)).differentiableAt (by simp)
    rw [fderiv_comp z hd hf,hτ.deriv (mem_extChartAt_source _) hτ.mem]
    change fderiv ℝ τ (R.f z) (fderiv ℝ R.f z u) = fderiv ℝ τ _ (chartD I (F z) (F z) _)
    rw [push_chart P R hz hR,ha z hz hR]

theorem scalar_smooth (hφ : SmoothScalar I φ) : ChartSmooth (slab s) fun y => φ (F y) := by
  intro z hz
  obtain ⟨f,W,hW,hm,hf,he,-⟩ := scalar_rep P hφ hz
  exact ⟨f,W,hW,hm,hf,he.symm⟩

theorem scalar_deriv (hφ : SmoothScalar I φ) (hz : z ∈ slab s) (u : ChartPoint) :
    fderivWithin ℝ (fun y => φ (F y)) (slab s) z u = mvfderiv I φ (F z) (push I g t F z u) := by
  obtain ⟨f,W,hW,hm,hf,he,hd⟩ := scalar_rep P hφ hz
  rw [fderivWithin_agree (slab_unique h₀ z hz) hW hz hm he
    ((hf.contDiffAt (hW.mem_nhds hm)).differentiableAt (by simp)),hd]

end Scalar

section Field

variable {Z : ∀ p : M, TangentSpace I p} {Y : ChartPoint → ChartPoint}

/-- The pull-back of a smooth field has a smooth local extension. In a patch of the product it
transports the covariant derivative. -/
theorem field_rep (hZ : SmoothField I Z)
    (hY : ∀ y ∈ slab s, push I g t F y (Y y) = Z (F y)) (hz : z ∈ slab s) :
    ∃ (C : Patch I g (Time.Domain.closedInterval h₀) t F ident) (f : ChartPoint → ChartPoint)
      (W : Set ChartPoint), z ∈ C.W ∧ IsOpen W ∧ z ∈ W ∧ ContDiffOn ℝ ∞ f W ∧
      EqOn Y f (slab s ∩ W) ∧
      ∀ u, fderiv ℝ C.R.f z (fderiv ℝ f z u + christoffel C.B z u (f z)) =
        chartD I C.a (F z)
          (P.metric.toSmoothMetric.vectorDerivative Z (F z) (push I g t F z u)) := by
  obtain ⟨C,hw⟩ := exists_patch P hz
  have hm := patch_metric C hz hw
  have hp := patch_point C hz hw
  have hq := patch_mem C hz hw
  obtain ⟨Y',D,hD⟩ := hZ (F z) C.a hm.source
  have hf := C.pull.smooth
  have hdf : ContDiffOn ℝ ∞ (fderiv ℝ C.R.f) C.W :=
    hf.fderiv_of_isOpen C.block.isOpen (by simp)
  -- the points at which the vector representative is used and the differential is invertible
  let N : Set (Lin ChartPoint E) := range ((↑) : (ChartPoint ≃L[ℝ] E) → ChartPoint →L[ℝ] E)
  have hN : IsOpen N := ContinuousLinearEquiv.isOpen
  let W := (C.W ∩ C.R.f ⁻¹' D) ∩ (C.W ∩ fderiv ℝ C.R.f ⁻¹' N)
  have hW : IsOpen W := (hf.continuousOn.isOpen_inter_preimage C.block.isOpen hD.isOpen).inter
    (hdf.continuousOn.isOpen_inter_preimage C.block.isOpen hN)
  have hWz : z ∈ W := by
    refine ⟨⟨hw,?_⟩,hw,C.pull.invertible hq⟩
    rw [mem_preimage,hp]
    exact hD.mem
  let f : ChartPoint → ChartPoint := fun y => (fderiv ℝ C.R.f y).inverse (Y' (C.R.f y))
  have hfW : ContDiffOn ℝ ∞ f W := by
    intro y hy
    have h₁ : ContDiffAt ℝ ∞ (fderiv ℝ C.R.f) y :=
      hdf.contDiffAt (C.block.isOpen.mem_nhds hy.1.1)
    have h₂ : ContDiffAt ℝ ∞ (fun y => (fderiv ℝ C.R.f y).inverse) y :=
      (ContinuousLinearMap.IsInvertible.contDiffAt_map_inverse (n := ∞) hy.2.2).comp y h₁
    have h₃ : ContDiffAt ℝ ∞ (fun y => Y' (C.R.f y)) y :=
      (hD.smooth.contDiffAt (hD.isOpen.mem_nhds hy.1.2)).comp y
        (hf.contDiffAt (C.block.isOpen.mem_nhds hy.1.1))
    exact (h₂.clm_apply h₃).contDiffWithinAt
  have he : EqOn Y f (slab s ∩ W) := by
    intro y hy
    have hyp := patch_point C hy.1 hy.2.1.1
    have hyD : extChartAt I C.a (F y) ∈ D := by
      rw [← hyp]
      exact hy.2.1.2
    have h : fderiv ℝ C.R.f y (Y y) = Y' (C.R.f y) := by
      rw [← push_eval C P hy.1 hy.2.1.1,hY y hy.1,hyp]
      exact (hD.eval (patch_metric C hy.1 hy.2.1.1).source hyD).symm
    have hi : (fderiv ℝ C.R.f y).IsInvertible := hy.2.2.2
    exact (hi.inverse_apply_eq.mpr h.symm).symm
  refine ⟨C,f,W,hw,hW,hWz,hfW,he,fun u => ?_⟩
  have H := C.pull.direction_map (Y := f) (Y' := Y')
    (fun y hy => (C.pull.invertible hy).self_apply_inverse _) hq
    ((hfW.contDiffAt (hW.mem_nhds hWz)).differentiableAt (by simp))
    ((hD.smooth.contDiffAt (hD.isOpen.mem_nhds hWz.1.2)).differentiableAt (by simp)) u
  rw [H,← push_eval C P hz hw,hp]
  exact (P.metric.toSmoothMetric.vectorDerivative_eval P.atlas hZ hm hD _).symm

theorem field_smooth (hZ : SmoothField I Z)
    (hY : ∀ y ∈ slab s, push I g t F y (Y y) = Z (F y)) : ChartSmooth (slab s) Y := by
  intro z hz
  obtain ⟨_,f,W,-,hW,hm,hf,he,-⟩ := field_rep P hZ hY hz
  exact ⟨f,W,hW,hm,hf,he.symm⟩

/-- The coordinate derivative of a pulled-back field is the covariant derivative. -/
theorem derivative_push (hZ : SmoothField I Z)
    (hY : ∀ y ∈ slab s, push I g t F y (Y y) = Z (F y)) (hz : z ∈ slab s) (u : ChartPoint) :
    push I g t F z ((fields I g t F e s).derivative Y z u) =
      P.metric.toSmoothMetric.vectorDerivative Z (F z) (push I g t F z u) := by
  obtain ⟨C,f,W,hw,hW,hm,hf,he,hd⟩ := field_rep P hZ hY hz
  have hs := (patch_metric C hz hw).source
  have h := fderivWithin_agree (slab_unique h₀ z hz) hW hz hm he
    ((hf.contDiffAt (hW.mem_nhds hm)).differentiableAt (by simp))
  apply (chartD_invertible I hs).injective
  rw [← hd u,push_eval C P hz hw,Fields.derivative,h,Γ_patch C hz hw,he ⟨hz,hm⟩]
  rfl

end Field

section Entries

/-- The lapse is smooth up to the caps. -/
theorem n_smooth : ChartSmooth (slab s) (fields I g t F e s).n := by
  intro z hz
  obtain ⟨C,hw⟩ := exists_patch P hz
  exact ⟨C.n,C.W,C.block.isOpen,hw,C.block.lapse,fun y hy => patch_n C hy.1 hy.2⟩

/-- The leaf metrics are smooth up to the caps. -/
theorem g_smooth : ChartSmooth (slab s) (fields I g t F e s).g := by
  intro z hz
  obtain ⟨C,hw⟩ := exists_patch P hz
  exact ⟨C.h,C.W,C.block.isOpen,hw,C.block.spatial,fun y hy => patch_g C hy.1 hy.2⟩

omit [IsManifold I ∞ M] in
theorem n_pos (z : ChartPoint) : 0 < (fields I g t F e s).n z := lapse_pos (P.timelike _)

theorem g_symm (hz : z ∈ slab s) (u v : ChartSpace) :
    (fields I g t F e s).g z u v = (fields I g t F e s).g z v u :=
  (P.slice_metric (s := z.1) hz.1).symm z.2 u v

theorem g_pos (hz : z ∈ slab s) (v : ChartSpace) (hv : v ≠ 0) :
    0 < (fields I g t F e s).g z v v := (P.slice_metric (s := z.1) hz.1).positive z.2 v hv

theorem ortho (h : ∀ p, Observer.LorentzFrame (g p).toBilinForm (e p) 0) (hz : z ∈ slab s) :
    Observer.LorentzFrame ((fields I g t F e s).metric z).toBilinForm
      ((fields I g t F e s).frame z) 0 := by
  intro i j
  refine Eq.trans ?_ (h (F z) i j)
  change (fields I g t F e s).metric z ((fields I g t F e s).e i z) ((fields I g t F e s).e j z) =
    g (F z) (e (F z) i) (e (F z) j)
  rw [metric_push P hz,frame_push P hz,frame_push P hz]

variable (hs : ∀ i, SmoothField I fun p => e p i)
include hs

theorem frame_smooth (i : Fin 4) : ChartSmooth (slab s) ((fields I g t F e s).e i) :=
  field_smooth P (hs i) fun _ hy => frame_push P hy i

/-- The connection matrices in the pulled-back frame. -/
theorem Aform_push (hz : z ∈ slab s) (u : ChartPoint) (i j : Fin 4) :
    (fields I g t F e s).Aform z u i j = (e (F z)).repr
      (P.metric.toSmoothMetric.vectorDerivative (fun p => e p j) (F z) (push I g t F z u)) i := by
  refine (frame_repr P hz _ i).trans ?_
  rw [derivative_push P (hs j) (fun _ hy => frame_push P hy j) hz]

end Entries

section Second

theorem T_smooth : ChartSmooth (slab s) (fields I g t F e s).T :=
  field_smooth P (P.metric.toSmoothMetric.smooth_normal P.clock P.timelike) fun y _ => push_T P y

/-- The second fundamental form of the leaves in normal coordinates. -/
theorem k_push (hz : z ∈ slab s) (u v : ChartSpace) :
    (fields I g t F e s).k z u v = P.metric.toSmoothMetric.secondForm t (F z)
      (push I g t F z (0,u)) (push I g t F z (0,v)) := by
  have h := derivative_push (e := e) P (P.metric.toSmoothMetric.smooth_normal P.clock P.timelike)
    (fun y _ => push_T (e := e) P y) hz (0,u)
  rw [Fields.k,Bel.Region.second,← Fields.derivative_eq,metric_push P hz,h]
  rfl

end Second

end Curvature.Optical.Lapse.Labels
