import Curvature.Aggregation.SpectralSum.SliceDivergence

/-!
# Differentiation of the outputs

For Lemma `st:fd147-1:tensor-annuli`. For a smooth real amplitude `z` and a datum on a compact
annulus the output `A_zh` is continuous with continuous spatial derivatives up to both caps, with
`∂_vA_zh = A_{∂_vz}h - iA_{b⁻¹g(N,v)z}(λh)`. The slice divergence, extended linearly to complex
fields, satisfies `div A_{zN}h = A_{div(zN)}h - iA_{b⁻¹z}(λh)`.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation

open Angular (Space Sphere)
open Optical.AngularGeometry (NormalSlab)
open Optical.Buffer (SliceFrame)
open Optical.Canonical (sliceDiv)
open Spectral hiding annulus
open SpectralSum
open Strichartz (inversePower radialPower)

namespace SpectralSum

/-- The real part of a complex field. -/
def realField (J : ℝ × Space → CSpace) (x : ℝ × Space) : Space := WithLp.toLp 2 fun i => (J x i).re

/-- The imaginary part of a complex field. -/
def imagField (J : ℝ × Space → CSpace) (x : ℝ × Space) : Space := WithLp.toLp 2 fun i => (J x i).im

/-- The complex linear extension of the slice divergence, `div(V+iW) = div V + i div W`. -/
def complexDiv {T : Time.Domain} (D : NormalSlab T Space Space) (J : ℝ × Space → CSpace)
    (x : ℝ × Space) : ℂ :=
  (sliceDiv D (realField J) x : ℂ) + Complex.I * (sliceDiv D (imagField J) x : ℂ)

/-- The spatial derivative of a product. -/
theorem spaceD_mul {f g : ℝ × Space → ℂ} {x : ℝ × Space}
    (hf : DifferentiableAt ℝ (fun y => f (x.1,y)) x.2)
    (hg : DifferentiableAt ℝ (fun y => g (x.1,y)) x.2) (v : Space) :
    spaceD (fun y => f y * g y) x v = f x * spaceD g x v + g x * spaceD f x v :=
  congrArg (fun L : Space →L[ℝ] ℂ => L v) (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv

theorem spaceD_ofReal {f : ℝ × Space → ℝ} {x : ℝ × Space}
    (hf : DifferentiableAt ℝ (fun y => f (x.1,y)) x.2) (v : Space) :
    spaceD (fun y => (f y : ℂ)) x v = (spaceD f x v : ℂ) :=
  congrArg (fun L : Space →L[ℝ] ℂ => L v)
    (Complex.ofRealCLM.hasFDerivAt.comp x.2 hf.hasFDerivAt).fderiv

theorem spaceD_re {f : ℝ × Space → ℂ} {x : ℝ × Space}
    (hf : DifferentiableAt ℝ (fun y => f (x.1,y)) x.2) (v : Space) :
    spaceD (fun y => (f y).re) x v = (spaceD f x v).re :=
  congrArg (fun L : Space →L[ℝ] ℝ => L v)
    (Complex.reCLM.hasFDerivAt.comp x.2 hf.hasFDerivAt).fderiv

theorem spaceD_im {f : ℝ × Space → ℂ} {x : ℝ × Space}
    (hf : DifferentiableAt ℝ (fun y => f (x.1,y)) x.2) (v : Space) :
    spaceD (fun y => (f y).im) x v = (spaceD f x v).im :=
  congrArg (fun L : Space →L[ℝ] ℝ => L v)
    (Complex.imCLM.hasFDerivAt.comp x.2 hf.hasFDerivAt).fderiv

/-- The spatial derivative depends only on the values on the slice. -/
theorem spaceD_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℝ × Space → E}
    {x : ℝ × Space} (h : ∀ y, f (x.1,y) = g (x.1,y)) : spaceD f x = spaceD g x := by
  rw [spaceD,spaceD,funext h]

end SpectralSum

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A}

namespace SignedPrefix

variable {C : PrefixChoices p} {S η : ℝ} (X : SignedPrefix C S η)
    {x : ℝ × Space} {z w : ℝ × Space → Sphere → ℝ} {δ B : ℝ} {h : Space → ℂ}

/-- `div J = ρ⁻¹∑_i∂_i(ρJ^i)` for a complex field with components in `C¹`. -/
theorem complexDiv_density (hx : x.1 ∈ Icc 0 S) {J : ℝ × Space → CSpace}
    (hJ : ∀ i, ContDiffAt ℝ 1 (fun y => J (x.1,y) i) x.2) : complexDiv X.datum.slab J x =
      (X.rho x : ℂ)⁻¹ * ∑ i, spaceD (fun y => (X.rho y : ℂ) * J y i) x (unitVec i) := by
  have hr : DifferentiableAt ℝ (fun y => X.rho (x.1,y)) x.2 :=
    (((SmoothAmp.of_space X.rho_smooth).slice hx ⟨EuclideanSpace.single 0 1,by simp⟩).differentiable
      (by simp)) x.2
  have hR : ContDiffAt ℝ 1 (fun y => realField J (x.1,y)) x.2 :=
    contDiffAt_euclidean.mpr fun i => Complex.reCLM.contDiff.contDiffAt.comp x.2 (hJ i)
  have hI : ContDiffAt ℝ 1 (fun y => imagField J (x.1,y)) x.2 :=
    contDiffAt_euclidean.mpr fun i => Complex.imCLM.contDiff.contDiffAt.comp x.2 (hJ i)
  have hd (i : Fin 3) : DifferentiableAt ℝ (fun y => (X.rho (x.1,y) : ℂ) * J (x.1,y) i) x.2 :=
    (Complex.ofRealCLM.differentiableAt.comp x.2 hr).mul ((hJ i).differentiableAt one_ne_zero)
  have h1 (i : Fin 3) : spaceD (fun y => X.rho y * realField J y i) x (unitVec i) =
      (spaceD (fun y => (X.rho y : ℂ) * J y i) x (unitVec i)).re := by
    rw [← spaceD_re (hd i)]
    exact congrArg (fun L : Space →L[ℝ] ℝ => L (unitVec i))
      (spaceD_slice fun y => (Complex.re_ofReal_mul _ _).symm)
  have h2 (i : Fin 3) : spaceD (fun y => X.rho y * imagField J y i) x (unitVec i) =
      (spaceD (fun y => (X.rho y : ℂ) * J y i) x (unitVec i)).im := by
    rw [← spaceD_im (hd i)]
    exact congrArg (fun L : Space →L[ℝ] ℝ => L (unitVec i))
      (spaceD_slice fun y => (Complex.im_ofReal_mul _ _).symm)
  rw [complexDiv,X.sliceDiv_density hx hR,X.sliceDiv_density hx hI]
  simp only [h1,h2]
  rw [← Complex.re_sum,← Complex.im_sum]
  push_cast
  rw [mul_left_comm,← mul_add,mul_comm Complex.I,Complex.re_add_im]

/-! ### Linear rules -/

section Point

variable (hx : x.1 ∈ Icc 0 S) (hh : Integrable h)
include hx hh

theorem out_add (hz : Continuous (z x)) (hw : Continuous (w x)) :
    X.out (fun x θ => z x θ + w x θ) h x = X.out z h x + X.out w h x := by
  have h1 := X.synth_combine hx (q := fun x θ => (z x θ : ℂ)) (q' := fun x θ => (w x θ : ℂ))
    (Complex.continuous_ofReal.comp hz) (Complex.continuous_ofReal.comp hw) hh 1 1
  rw [one_smul,one_smul] at h1
  refine Eq.trans (X.synth_amplitude (fun θ => ?_) h) h1
  rw [one_smul,one_smul,Complex.ofReal_add]

theorem out_sum {ι : Type*} (s : Finset ι) {z : ι → ℝ × Space → Sphere → ℝ}
    (hz : ∀ i ∈ s, Continuous (z i x)) :
    X.out (fun x θ => ∑ i ∈ s, z i x θ) h x = ∑ i ∈ s, X.out (z i) h x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact X.synth_zero (fun θ => by simp only [Finset.sum_empty,Complex.ofReal_zero]) h
  | insert a s ha ih =>
    have h1 : Continuous fun θ => ∑ i ∈ s, z i x θ :=
      continuous_finsetSum s fun i hi => hz i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha,← ih fun i hi => hz i (Finset.mem_insert_of_mem hi),
      ← X.out_add hx hh (w := fun x θ => ∑ i ∈ s, z i x θ) (hz a (Finset.mem_insert_self a s)) h1]
    exact X.out_amplitude (fun θ => Finset.sum_insert ha) h

end Point

/-- A coefficient which does not depend on the angle is a factor. -/
theorem out_scale (a : ℝ) (h : Space → ℂ) (hz : ∀ θ, w x θ = a * z x θ) :
    X.out w h x = (a : ℂ) * X.out z h x := by
  refine Eq.trans (X.synth_amplitude (fun θ => ?_) h) (X.synth_smul (a : ℂ) (fun x θ =>
    (z x θ : ℂ)) h x)
  rw [hz,Complex.ofReal_mul,smul_eq_mul]

theorem out_off (hz : ∀ θ, z x θ = 0) (h : Space → ℂ) : X.out z h x = 0 :=
  X.synth_zero (fun θ => by rw [hz,Complex.ofReal_zero]) h

/-! ### Regularity and derivatives -/

/-- The output of a smooth amplitude and its spatial derivative. -/
theorem out_regular (hδ : 0 < δ) (hz : SmoothAmp S z) (d : Datum (band δ B) h) :
    SpaceC1 S (X.out z h) ∧ ∀ x : ℝ × Space, x.1 ∈ Icc 0 S → ∀ v : Space,
      spaceD (X.out z h) x v = X.out (fun x θ => spaceD (fun y => z y θ) x v) h x -
        Complex.I * X.out (fun x θ => (X.b x θ)⁻¹ * X.datum.slab.slice x (X.N x θ) v * z x θ)
          (radialPower 1 h) x := by
  obtain ⟨h1,h2⟩ := X.synth_regular hδ hz.ofReal d
  refine ⟨h1,fun x hx v => (h2 x hx v).trans ?_⟩
  rw [smul_eq_mul]
  refine congrArg₂ (· - Complex.I * ·) (X.synth_amplitude (fun θ => ?_) h)
    (X.synth_amplitude (fun θ => ?_) _)
  · exact spaceD_ofReal ((hz.hasFDerivAt hx θ).differentiableAt) v
  · rw [smul_eq_mul]
    push_cast
    rfl

/-- The vector output `A_{zN}h`. -/
def vectorOut (z : ℝ × Space → Sphere → ℝ) (h : Space → ℂ) : ℝ × Space → CSpace :=
  X.synth (fun x θ => scaled (z x θ) (X.N x θ)) h

theorem normal_component (i : Fin 3) : SmoothAmp S fun x θ => X.N x θ i :=
  X.normal_smooth.post (φ := fun v : Space => v i) (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

theorem vector_fibre (hz : SmoothAmp S z) (hx : x.1 ∈ Icc 0 S) :
    Continuous fun θ => scaled (z x θ) (X.N x θ) := by
  refine (PiLp.continuous_toLp 2 fun _ : Fin 3 => ℂ).comp (continuous_pi fun i => ?_)
  exact (Complex.continuous_ofReal.comp (hz.fibre hx)).mul
    (Complex.continuous_ofReal.comp ((X.normal_component i).fibre hx))

/-- The Cartesian components of `A_{zN}h`. -/
theorem vectorOut_apply (hz : SmoothAmp S z) (hx : x.1 ∈ Icc 0 S) (hh : Integrable h) (i : Fin 3) :
    X.vectorOut z h x i = X.out (fun x θ => z x θ * X.N x θ i) h x := by
  refine (X.synth_component hx (X.vector_fibre hz hx) hh i).trans
    (X.synth_amplitude (fun θ => ?_) h)
  rw [scaled_apply,Complex.ofReal_mul]

/-- The components of `A_{zN}h` in an adapted frame. -/
theorem vectorOut_frame (F : SliceFrame X.datum.slab) (hz : SmoothAmp S z) (hx : x.1 ∈ Icc 0 S)
    (hh : Integrable h) : vecLength X.datum.slab x (X.vectorOut z h x) ^ 2 =
      ∑ k, ‖X.out (fun x θ => z x θ * X.datum.slab.slice x (X.N x θ) (F.E k x)) h x‖ ^ 2 := by
  refine (X.synth_length hx (X.vector_fibre hz hx) hh F).trans
    (Finset.sum_congr rfl fun k _ => ?_)
  congr 2
  refine X.synth_amplitude (fun θ => ?_) h
  rw [lowerC_scaled,Complex.ofReal_mul]

/-- `A_{zN}h = ∑_kA_{zg(N,E_k)}h E_k`. -/
theorem vectorOut_expand (F : SliceFrame X.datum.slab) (hz : SmoothAmp S z) (hx : x.1 ∈ Icc 0 S)
    (hh : Integrable h) (i : Fin 3) : X.vectorOut z h x i = ∑ k, (F.E k x i : ℂ) *
      X.out (fun x θ => z x θ * X.datum.slab.slice x (X.N x θ) (F.E k x)) h x := by
  rw [X.vectorOut_apply hz hx hh i]
  have h1 (k : Fin 3) : SmoothAmp S fun x θ =>
      F.E k x i * (z x θ * X.datum.slab.slice x (X.N x θ) (F.E k x)) :=
    (SmoothAmp.of_space ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn
      (X.frame_contDiff F k))).mul (hz.mul (X.component_smooth F k))
  have h2 := X.out_sum hx hh Finset.univ (z := fun k x θ => F.E k x i * (z x θ *
    X.datum.slab.slice x (X.N x θ) (F.E k x))) fun k _ => (h1 k).fibre hx
  refine (X.out_amplitude (fun θ => ?_) h).trans (h2.trans
    (Finset.sum_congr rfl fun k _ => X.out_scale _ h fun θ => rfl))
  have h3 := congrArg (fun v : Space => z x θ * v i) (F.expand hx (X.N x θ))
  refine h3.trans ?_
  change z x θ * (∑ k, X.datum.slab.slice x (X.N x θ) (F.E k x) • F.E k x) i = _
  have h4 : (∑ k, X.datum.slab.slice x (X.N x θ) (F.E k x) • F.E k x) i =
      ∑ k, X.datum.slab.slice x (X.N x θ) (F.E k x) * F.E k x i := by
    rw [WithLp.ofLp_sum,Finset.sum_apply]
    rfl
  rw [h4,Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- `div A_{zN}h = A_{div(zN)}h - iA_{b⁻¹z}(λh)`. -/
theorem vectorOut_div (hδ : 0 < δ) (hz : SmoothAmp S z) (d : Datum (band δ B) h)
    (hx : x.1 ∈ Icc 0 S) : complexDiv X.datum.slab (X.vectorOut z h) x =
      X.out (X.divN z) h x - Complex.I * X.out (fun x θ => (X.b x θ)⁻¹ * z x θ)
        (radialPower 1 h) x := by
  have hh := d.integrable (band_support hδ)
  have hh' := (radial_band d 1).1.integrable (band_support hδ)
  have hr : SmoothAmp S fun x _ => X.rho x := .of_space X.rho_smooth
  have hN (i : Fin 3) := hz.mul (X.normal_component i)
  have hP (i : Fin 3) := hr.mul (hN i)
  have hb : SmoothAmp S fun x θ => (X.b x θ)⁻¹ :=
    X.lapse_smooth.inv fun x hx θ => (X.lapse_pos hx θ).ne'
  have h1 (i : Fin 3) (y : Space) : (X.rho (x.1,y) : ℂ) * X.vectorOut z h (x.1,y) i =
      X.out (fun x θ => X.rho x * (z x θ * X.N x θ i)) h (x.1,y) := by
    rw [X.vectorOut_apply hz (x := (x.1,y)) hx hh i]
    exact (X.out_scale _ h fun θ => rfl).symm
  have h2 (i : Fin 3) : ContDiffAt ℝ 1 (fun y => X.vectorOut z h (x.1,y) i) x.2 := by
    have h3 := ((X.out_regular hδ (hN i) d).1.slice hx).contDiffAt (x := x.2)
    refine h3.congr_of_eventuallyEq (.of_forall fun y => ?_)
    exact X.vectorOut_apply hz (x := (x.1,y)) hx hh i
  have h4 (i : Fin 3) : spaceD (fun y => (X.rho y : ℂ) * X.vectorOut z h y i) x (unitVec i) =
      X.out (fun x θ => spaceD (fun y => X.rho y * (z y θ * X.N y θ i)) x (unitVec i)) h x -
        Complex.I * X.out (fun x θ => (X.b x θ)⁻¹ * X.datum.slab.slice x (X.N x θ) (unitVec i) *
          (X.rho x * (z x θ * X.N x θ i))) (radialPower 1 h) x := by
    rw [spaceD_slice (h1 i)]
    exact (X.out_regular hδ (hP i) d).2 x hx (unitVec i)
  have h5 (i : Fin 3) : SmoothAmp S fun x θ => (X.b x θ)⁻¹ *
      X.datum.slab.slice x (X.N x θ) (unitVec i) * (X.rho x * (z x θ * X.N x θ i)) :=
    (hb.mul (X.conormal_smooth.apply (.const (unitVec i)))).mul (hP i)
  have hρ : (X.rho x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (X.rho_pos hx).ne'
  rw [X.complexDiv_density hx h2]
  simp only [h4]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,
    ← X.out_sum hx hh Finset.univ fun i _ => ((hP i).direction X.datum.pos (unitVec i)).fibre hx,
    ← X.out_sum hx hh' Finset.univ fun i _ => (h5 i).fibre hx]
  have h6 : X.out (fun x θ => ∑ i, spaceD (fun y => X.rho y * (z y θ * X.N y θ i)) x (unitVec i))
      h x = (X.rho x : ℂ) * X.out (X.divN z) h x := X.out_scale _ h fun θ => by
    rw [X.divN_density hz hx θ,mul_inv_cancel_left₀ (X.rho_pos hx).ne']
  have h7 : X.out (fun x θ => ∑ i, (X.b x θ)⁻¹ * X.datum.slab.slice x (X.N x θ) (unitVec i) *
      (X.rho x * (z x θ * X.N x θ i))) (radialPower 1 h) x =
        (X.rho x : ℂ) * X.out (fun x θ => (X.b x θ)⁻¹ * z x θ) (radialPower 1 h) x :=
    X.out_scale _ _ fun θ => by
      have h8 : ∑ i, X.N x θ i * X.datum.slab.slice x (X.N x θ) (unitVec i) = 1 := by
        have h9 : X.datum.slab.slice x (X.N x θ) (∑ i, X.N x θ i • unitVec i) =
            ∑ i, X.N x θ i * X.datum.slab.slice x (X.N x θ) (unitVec i) := by
          simp only [map_sum,map_smul,smul_eq_mul]
        rw [← h9,sum_unitVec]
        exact (X.optical hx θ).2.2.2.2.2
      calc ∑ i, (X.b x θ)⁻¹ * X.datum.slab.slice x (X.N x θ) (unitVec i) *
            (X.rho x * (z x θ * X.N x θ i)) = X.rho x * ((X.b x θ)⁻¹ * z x θ) *
              ∑ i, X.N x θ i * X.datum.slab.slice x (X.N x θ) (unitVec i) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring
        _ = _ := by rw [h8,mul_one]
  rw [h6,h7]
  field_simp

end SignedPrefix

end Curvature.Aggregation
