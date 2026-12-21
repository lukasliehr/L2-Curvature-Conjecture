import Curvature.Einstein.GraphFlux.Primitive

/-!
# Leibniz rule for the upper face of the cap

After the affine rescaling the derivative of the Jacobian and the
time derivative combine to give exactly one boundary value. No
time derivative outside the closed cap occurs in the integral.

See `st:fm029-4:graph-flux`.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein.GraphFlux
open Sobolev (axis)

variable {ℓ b : ℝ} {f : Space → ℝ} {O : Set Domain} {p : Domain → ℝ}

variable (hf : ContDiff ℝ 1 f) (ht : ∀ x, f x ∈ Ioo ℓ b)
    (ho : IsOpen O) (hO : Icc ℓ b ×ˢ univ ⊆ O) (hp : ContDiffOn ℝ 1 p O)

include ht ho hO hp

theorem along_time (x : Space) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    let a := f x - ℓ
    let z := (a*s+ℓ,x)
    HasDerivAt (fun r => p (a*r+ℓ,x)) (fderiv ℝ p z (a,0)) s := by
  intro a z
  have hm : z ∈ O := hO ⟨in_interval (ht x) hs,trivial⟩
  have hd : HasDerivAt (fun r => (a*r+ℓ,x)) (a,0) s := by
    simpa using (((hasDerivAt_id' s).const_mul a).add_const ℓ).prodMk (hasDerivAt_const s x)
  exact ((hp.contDiffAt (ho.mem_nhds hm)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt s hd

include hf

theorem scaled_regular :
    ∃ U : Set (Space × ℝ), IsOpen U ∧ univ ×ˢ Icc (0:ℝ) 1 ⊆ U ∧
      ContDiffOn ℝ 1 (scaled ℓ f p) U := by
  let V := fun z : Space × ℝ => ((f z.1 - ℓ)*z.2+ℓ,z.1)
  have hc : ContDiff ℝ 1 V := by unfold V; fun_prop
  refine ⟨V ⁻¹' O,ho.preimage hc.continuous,fun z hz => hO ⟨in_interval (ht _) hz.2,trivial⟩,?_⟩
  exact ((hf.comp contDiff_fst).sub contDiff_const).contDiffOn.mul
    (hp.comp hc.contDiffOn (fun _ hz => hz))

theorem scaled_deriv (x v : Space) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    let a := f x - ℓ
    let c := fderiv ℝ f x v
    let z := (a*s+ℓ,x)
    fderiv ℝ (scaled ℓ f p) (x,s) (v,0) =
      (c*p z + (s*c)*fderiv ℝ p z (a,0)) + a*fderiv ℝ p z (0,v) := by
  intro a c z
  obtain ⟨U,hu,hsub,hg⟩ := scaled_regular hf ht ho hO hp
  have hd := ((hg.contDiffAt (hu.mem_nhds (hsub (show (x,s) ∈ univ ×ˢ Icc (0:ℝ) 1
    from ⟨trivial,hs⟩)))).differentiableAt one_ne_zero).hasFDerivAt
  have he : z ∈ O := hO ⟨in_interval (ht x) hs,trivial⟩
  have hx : HasDerivAt (fun r : ℝ => x + r • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have h₀ : x + (0:ℝ) • v = x := by simp
  have hv : HasDerivAt (fun r : ℝ => f (x + r • v) - ℓ) c 0 :=
    ((hf.differentiable one_ne_zero x).hasFDerivAt.comp_hasDerivAt_of_eq 0 hx h₀.symm).sub_const ℓ
  have h₁ := ((hv.mul_const s).add_const ℓ).prodMk hx
  have h₂ := ((hp.contDiffAt (ho.mem_nhds he)).differentiableAt one_ne_zero).hasFDerivAt
    |>.comp_hasDerivAt_of_eq (0:ℝ) h₁ (by simp [z,a])
  have h₃ := hd.comp_hasDerivAt_of_eq (0:ℝ) (hx.prodMk (hasDerivAt_const 0 s)) (by simp)
  have h₄ := hv.mul h₂
  have h' := h₃.unique h₄
  simp only [Function.comp_apply,zero_smul,add_zero] at h'
  rw [h']
  change c * p z + a * fderiv ℝ p z (c*s,v) = _
  rw [show (c*s,v) = (c*s) • ((1:ℝ),(0:Space)) + (0,v) by simp,
    show (a,(0:Space)) = a • ((1:ℝ),(0:Space)) by simp,map_add,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul]
  ring

theorem primitive_line (x v : Space) :
    HasLineDerivAt ℝ (primitive ℓ f p)
      (fderiv ℝ f x v * p (f x,x) + primitive ℓ f (fun z => fderiv ℝ p z (0,v)) x) x v := by
  obtain ⟨U,hu,hsub,hg⟩ := scaled_regular hf ht ho hO hp
  have hh := spatial_integral hu hsub hg x v
  have hp' : primitive ℓ f p = fun y => ∫ s in (0:ℝ)..1, scaled ℓ f p (y,s) :=
    funext (primitive_eq _ _ _)
  let a := f x - ℓ
  let c := fderiv ℝ f x v
  let z := fun s : ℝ => (a*s+ℓ,x)
  let k := fun s => s*c*p (z s)
  let k' := fun s => c*p (z s) + (s*c)*fderiv ℝ p (z s) (a,0)
  let d := fun s => a*fderiv ℝ p (z s) (0,v)
  have hz : MapsTo z (Icc 0 1) O := fun _ hs => hO ⟨in_interval (ht x) hs,trivial⟩
  have hzc : Continuous z := by unfold z; fun_prop
  have hc := hp.continuousOn.comp hzc.continuousOn hz
  have hj := (hp.continuousOn_fderiv_of_isOpen ho le_rfl).comp hzc.continuousOn hz
  have hkc : ContinuousOn k (Icc 0 1) := (continuousOn_id.mul continuousOn_const).mul hc
  have hk' : ContinuousOn k' (Icc 0 1) :=
    (continuousOn_const.mul hc).add ((continuousOn_id.mul continuousOn_const).mul
      (hj.clm_apply continuousOn_const))
  have hd : ContinuousOn d (Icc 0 1) := continuousOn_const.mul (hj.clm_apply continuousOn_const)
  have hk (s) (hs : s ∈ Ioo (0:ℝ) 1) : HasDerivAt k (k' s) s := by
    simpa only [k,k',z,a,id_eq,one_mul] using!
      ((hasDerivAt_id' s).mul_const c).mul (along_time ht ho hO hp x s (Ioo_subset_Icc_self hs))
  obtain ⟨hi,he⟩ := HarmonicBackground.interval_continuous zero_le_one hkc hk hk'
  have he' : (∫ s in (0:ℝ)..1, fderiv ℝ (scaled ℓ f p) (x,s) (v,0)) =
      fderiv ℝ f x v * p (f x,x) + primitive ℓ f (fun z => fderiv ℝ p z (0,v)) x := by
    have H : (∫ s in (0:ℝ)..1, fderiv ℝ (scaled ℓ f p) (x,s) (v,0)) =
        ∫ s in (0:ℝ)..1, k' s + d s := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le zero_le_one] at hs
      exact scaled_deriv hf ht ho hO hp x v s hs
    rw [H,intervalIntegral.integral_add hi (hd.intervalIntegrable_of_Icc zero_le_one),he,primitive_eq]
    simp [k,z,a,c,scaled,d]
  rwa [← hp',he'] at hh

end Curvature.Einstein.GraphFlux
