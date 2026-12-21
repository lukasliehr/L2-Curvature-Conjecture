import Curvature.Einstein.ConeGauge.Source

/-!
# Expanding the second covariant derivative

Apply the product rule before contracting. The difference between the
ordinary and covariant second partial depends linearly on the four
values and the sixteen first derivatives, with no second gauge jet.

See `st:einstein-a:gauge-wave`, `st:a3-end-wave:cones`.
-/

open Filter Module Set
open scoped Matrix.Norms.L2Operator ContDiff Topology
noncomputable section

namespace Curvature.Einstein.ConeGauge
open Sobolev (axis)

def data (D : Set X) (g : X → Sym 4) (x : X) : Data :=
  (gaugeColumn D g x,fun i => fderivWithin ℝ (gaugeColumn D g) D x (axis i))

def second (D : Set X) (g : X → Sym 4) (x : X) (a b : Fin 4) : X :=
  fderivWithin ℝ (fun y => fderivWithin ℝ (gaugeColumn D g) D y (axis b)) D x (axis a)

variable {D : Set X} {g : X → Sym 4} {x : X}
    (hu : UniqueDiffOn ℝ D) (hg : ContDiffOn ℝ ∞ g D) (hd : MapsTo g D regular)

include hu hg hd

theorem data_smooth : ContDiffOn ℝ ∞ (data D g) D := by
  have hc := gaugeColumn_smooth hu hg hd
  refine hc.prodMk (contDiffOn_pi.mpr fun i => ?_)
  exact (hc.fderivWithin hu (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply contDiffOn_const

theorem second_smooth (a b : Fin 4) : ContDiffOn ℝ ∞ (fun x => second D g x a b) D := by
  have hc := gaugeColumn_smooth hu hg hd
  have hh := (hc.fderivWithin hu (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply
    (contDiffOn_const (c := axis b))
  exact (hh.fderivWithin hu (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply contDiffOn_const

theorem first_apply (hx : x ∈ D) (a i : Fin 4) :
    first a i (data D g x) = fderivWithin ℝ (CWithin D g i) D x (axis a) := by
  let L : X →L[ℝ] ℝ := EuclideanSpace.proj i
  have hc := ((gaugeColumn_smooth hu hg hd).differentiableOn (by simp) x hx).hasFDerivWithinAt
  have hh := (L.hasFDerivAt.comp_hasFDerivWithinAt x hc).fderivWithin (hu x hx)
  exact (DFunLike.congr_fun hh (axis a)).symm

theorem second_apply (hx : x ∈ interior D) (a b i : Fin 4) :
    second D g x a b i = fderiv ℝ (fun y => fderiv ℝ (C g i) y (axis b)) x (axis a) := by
  let L : X →L[ℝ] ℝ := EuclideanSpace.proj i
  let F (y : X) := fderivWithin ℝ (gaugeColumn D g) D y (axis b)
  have hc : ContDiffOn ℝ ∞ F D :=
    ((gaugeColumn_smooth hu hg hd).fderivWithin hu
      (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply contDiffOn_const
  have hn := mem_interior_iff_mem_nhds.mp hx
  have hd' := (hc.contDiffAt hn).differentiableAt (by simp)
  have he : L ∘ F =ᶠ[𝓝 x] fun y => fderiv ℝ (C g i) y (axis b) := by
    filter_upwards [isOpen_interior.mem_nhds hx] with y hy
    exact (first_apply hu hg hd (interior_subset hy) b i).trans
      (DFunLike.congr_fun (CWithin_deriv hy i) _)
  rw [← he.fderiv_eq, (L.hasFDerivAt.comp x hd'.hasFDerivAt).fderiv,
    second, fderivWithin_of_mem_nhds hn]
  rfl

theorem covariant_apply (hx : x ∈ interior D) (b ν : Fin 4) :
    covariant D g x b ν (data D g x) = nablaC g x b ν := by
  rw [← nablaCWithin_eq hx,covariant,sub_apply,first_apply hu hg hd (interior_subset hx)]
  simp only [nablaCWithin,sum_apply,smul_apply,smul_eq_mul]
  rfl

omit hu in
private theorem differentiated_nabla (hx : x ∈ interior D) (a b ν : Fin 4) :
    fderiv ℝ (fun y => nablaC g y b ν) x (axis a) =
      fderiv ℝ (fun y => fderiv ℝ (C g ν) y (axis b)) x (axis a) -
      ∑ i, (fderiv ℝ (Γ g i b ν) x (axis a) * C g i x +
        Γ g i b ν x * fderiv ℝ (C g i) x (axis a)) := by
  have hs := hg.mono (interior_subset (s := D))
  have hr := hd.mono_left (interior_subset (s := D))
  have hn := isOpen_interior.mem_nhds hx
  have hh (i : Fin 4) : DifferentiableAt ℝ (Γ g i b ν) x :=
    ((christoffel_smooth isOpen_interior hs hr i b ν).contDiffAt hn).differentiableAt (by simp)
  have hc (i) := C_smooth isOpen_interior hs hr i
  have he (i) := ((hc i).contDiffAt hn).differentiableAt (by simp)
  have ht := ((((hc ν).fderiv_of_isOpen isOpen_interior
    (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply (contDiffOn_const (c := axis b))).contDiffAt
      hn).differentiableAt (by simp)
  have hp (i : Fin 4) (_ : i ∈ Finset.univ) :
      DifferentiableAt ℝ (fun y => Γ g i b ν y * C g i y) x := (hh i).mul (he i)
  unfold nablaC
  change fderiv ℝ (fun y => fderiv ℝ (C g ν) y (axis b) -
    ∑ i, Γ g i b ν y * C g i y) x (axis a) = _
  rw [fderiv_fun_sub ht (DifferentiableAt.fun_sum hp),sub_apply,fderiv_fun_sum hp,sum_apply]
  refine congrArg (_ - ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [fderiv_fun_mul (hh i) (he i),add_apply,smul_apply,smul_apply,smul_eq_mul,
    smul_eq_mul,add_comm,mul_comm (C g i x)]

theorem remainder_apply (hx : x ∈ interior D) (a b ν : Fin 4) :
    second D g x a b ν - remainder D g x a b ν (data D g x) = nabla2C g x a b ν := by
  rw [second_apply hu hg hd hx,nabla2C,differentiated_nabla hg hd hx]
  have hv (i) : value i (data D g x) = C g i x := (CWithin_germ hx i).eq_of_nhds
  simp only [remainder,add_apply,sum_apply,smul_apply,smul_eq_mul,hv,
    first_apply hu hg hd (interior_subset hx), CWithin_deriv hx, ΓWithin_deriv hx,
    (ΓWithin_germ hx _ _ _).eq_of_nhds, covariant_apply hu hg hd hx]
  simp only [Γ,sub_sub]

end Curvature.Einstein.ConeGauge
