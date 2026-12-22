import Curvature.Optical.BoundaryOptics.Forms

/-!
# Screen contractions from spatial data

Compute the trace and the squared norm as traces of spatial
endomorphisms. Both contractions extend across a time cap without
choosing a smooth orthonormal frame.
-/

open Filter Set Manifold IsManifold Module
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.BoundaryOptics.Input

open NormalFoliation Coarea ClosedData Chart

variable {c : ℝ} (d : Input c) {z : Z} {κ : Type*} [Fintype κ]

def raised (z : Z) : Lin X X := (spatial d.a z).inverse.comp (d.chi z)
def adjoint (z : Z) : Lin X X := (spatial d.a z).inverse.comp (d.chi z).flip
def tau (z : Z) := traceL (E := X) (d.raised z)
def normSq (z : Z) := traceL (E := X) ((d.adjoint z).comp (d.raised z))

theorem raised_pair (hz : z ∈ slab c) (u v : X) :
    spatial d.a z (d.raised z u) v = d.chi z u v := by
  rw [raised,ContinuousLinearMap.comp_apply,(d.inv hz).self_apply_inverse]

theorem adjoint_pair (hz : z ∈ slab c) (u v : X) :
    spatial d.a z (d.adjoint z u) v = d.chi z v u := by
  rw [adjoint,ContinuousLinearMap.comp_apply,(d.inv hz).self_apply_inverse]
  rfl

theorem raised_ext (hz : z ∈ slab c) (hr : d.regular z) :
    ExtendsAt ∞ (slab c) z d.raised :=
  ((d.h_ext z hz).inverse hz (d.inv hz)).clm_comp (d.chi_ext hz hr) hz

theorem tau_ext (hz : z ∈ slab c) (hr : d.regular z) :
    ExtendsAt ∞ (slab c) z d.tau :=
  (d.raised_ext hz hr).smooth_comp hz (traceL (E := X)).contDiff

theorem normSq_ext (hz : z ∈ slab c) (hr : d.regular z) :
    ExtendsAt ∞ (slab c) z d.normSq := by
  have ht := (d.chi_ext hz hr).smooth_comp hz (flipOp (E := X) (F := ℝ)).contDiff
  have ha : ExtendsAt ∞ (slab c) z d.adjoint :=
    ((d.h_ext z hz).inverse hz (d.inv hz)).clm_comp ht hz
  exact (ha.clm_comp (d.raised_ext hz hr) hz).smooth_comp hz (traceL (E := X)).contDiff

theorem spatial_symm (hz : z ∈ slab c) (v w : X) :
    spatial d.a z v w = spatial d.a z w v :=
  (d.metric z.1 hz.1).symm z.2 v w

theorem raised_proj (hz : z ∈ slab c) (hr : d.regular z) (v : X) :
    d.raised z (d.proj z v) = d.raised z v := by
  apply (d.inv hz).injective
  ext w
  rw [d.raised_pair hz,d.raised_pair hz,d.proj_apply,map_sub,map_smul,sub_apply,smul_apply,
    (d.chi_N hz hr w).1,smul_zero,sub_zero]

theorem proj_raised (hz : z ∈ slab c) (hr : d.regular z) (v : X) :
    d.proj z (d.raised z v) = d.raised z v := by
  rw [d.proj_apply,d.spatial_symm hz,d.raised_pair hz,(d.chi_N hz hr v).2,zero_smul,sub_zero]

theorem trace_resolution (hz : z ∈ slab c) (e : κ → X)
    (he : ∀ v, d.proj z v = ∑ i, spatial d.a z (e i) v • e i)
    (A : Lin X X) (hA : ∀ v, A (d.proj z v) = A v) :
    traceL (E := X) A = ∑ i, spatial d.a z (A (e i)) (e i) := by
  have h : A.toLinearMap = ∑ i, (spatial d.a z (e i)).toLinearMap.smulRight (A (e i)) := by
    apply LinearMap.ext
    intro v
    simpa only [he,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smulRight_apply,
      ContinuousLinearMap.coe_coe] using (hA v).symm
  rw [traceL_apply,h,map_sum]
  exact Finset.sum_congr rfl fun i _ =>
    (LinearMap.trace_smulRight _ _).trans (d.spatial_symm hz _ _)

theorem contractions (hz : z ∈ slab c) (hr : d.regular z) (e : κ → X)
    (he : ∀ v, d.proj z v = ∑ i, spatial d.a z (e i) v • e i) :
    d.tau z = ∑ i, d.chi z (e i) (e i) ∧
    d.normSq z = ∑ i, ∑ j, d.chi z (e i) (e j) ^ 2 := by
  have hA (v : X) : ((d.adjoint z).comp (d.raised z)) (d.proj z v) =
      ((d.adjoint z).comp (d.raised z)) v := by
    rw [ContinuousLinearMap.comp_apply,d.raised_proj hz hr]
    rfl
  constructor
  · rw [tau,d.trace_resolution hz e he _ (d.raised_proj hz hr)]
    exact Finset.sum_congr rfl fun i _ => d.raised_pair hz _ _
  rw [normSq,d.trace_resolution hz e he _ hA]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.comp_apply,d.adjoint_pair hz]
  conv_lhs => rw [← d.proj_raised hz hr (e i),he,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,smul_eq_mul,d.spatial_symm hz,d.raised_pair hz,sq]

def plane (z : Z) := LinearMap.ker (dx c d.u z).toLinearMap

def gamma (z : Z) : LinearMap.BilinForm ℝ (d.plane z) :=
  (spatial d.a z).toBilinForm.compl₁₂ (d.plane z).subtype (d.plane z).subtype

theorem frame_exists (hz : z ∈ slab c) :
    ∃ b : Basis (Fin (finrank ℝ (d.plane z))) ℝ (d.plane z), Observer.OrthoFrame (d.gamma z) b := by
  refine exists_ortho_frame (B := d.gamma z) (fun u v => d.spatial_symm hz u v) ?_ rfl
  intro u hu
  exact (d.metric z.1 hz.1).positive z.2 (u : X) fun he => hu (Subtype.ext he)

theorem screen_contractions [DecidableEq κ] (hz : z ∈ slab c) (hr : d.regular z)
    {e : Basis κ ℝ (d.plane z)} (he : Observer.OrthoFrame (d.gamma z) e) :
    d.tau z = ∑ i, d.chi z (e i) (e i) ∧
    d.normSq z = ∑ i, ∑ j, d.chi z (e i) (e j) ^ 2 := by
  apply d.contractions hz hr (fun i => (e i).val)
  intro v
  let w : d.plane z := ⟨d.proj z v,d.proj_mem hz hr v⟩
  have hc (i : κ) : e.repr w i = spatial d.a z (e i) v := by
    rw [← he.coord]
    change spatial d.a z (d.proj z v) (e i) = _
    have hi : dx c d.u z (e i) = 0 := (e i).property
    rw [d.proj_apply,map_sub,sub_apply,map_smul,smul_apply,d.N_pair hz (e i),hi,
      mul_zero,smul_zero,sub_zero,d.spatial_symm hz]
  have hv := congrArg (d.plane z).subtype (e.sum_repr w)
  simp only [map_sum,map_smul,hc] at hv
  exact hv.symm

end Curvature.Optical.BoundaryOptics.Input
