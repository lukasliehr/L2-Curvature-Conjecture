import Curvature.Optical.Bootstrap.Joint.Path.Bounds

/-!
# Linearity of primitives on common rays

For `st:fd112-2:mass`, intersect the good rays before integrating.
The resulting equality holds at every upper time. In particular both
the bulk class and all prescribed spatial classes satisfy it.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Optical.Bootstrap.Joint

open Sharp (X Cutoff slab time primitive majorant primitive_eq)
open Heat.Parameter (Time)
open Planar.Euclidean (Output)
open Fourier.ProductL2 (slice slice_of_ae)

variable {s : ℝ} {E : Type*} {u v : PlaneEvent → E}

theorem bulk_of_times (he : ∀ᵐ x ∂volume, ∀ t : Time s, u (t,x) = v (t,x)) :
    u =ᵐ[slab s] v := by
  filter_upwards [RaySup.mem_strip s,Measure.quasiMeasurePreserving_snd.ae he] with z hz hx
  exact hx ⟨z.1,hz.1⟩

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem output_classical (hu : Output s u) : ClassicalPath (s := s) (primitive s u) :=
  ⟨_,continuousOn_iff_continuous_restrict.mp hu.continuous,fun t => hu.slice_ae t.property⟩

theorem output_primitive_add_rays (hu : Output s u) (hv : Output s v) :
    ∀ᵐ x ∂volume, ∀ t : ℝ, primitive s (u+v) (t,x) =
      (primitive s u + primitive s v) (t,x) := by
  filter_upwards [hu.rays,hv.rays] with x hx hy t
  have ha : Integrable (fun r => (u+v) (r,x)) (time s) := hx.add hy
  rw [Pi.add_apply,primitive_eq (hasFiniteIntegral_iff_enorm.mp ha.2),
    primitive_eq (hasFiniteIntegral_iff_enorm.mp hx.2),
    primitive_eq (hasFiniteIntegral_iff_enorm.mp hy.2)]
  exact integral_add hx.integrableOn hy.integrableOn

theorem output_primitive_smul_rays (hu : Output s u) (a : ℝ) :
    ∀ᵐ x ∂volume, ∀ t : ℝ, primitive s (a • u) (t,x) = (a • primitive s u) (t,x) := by
  filter_upwards [hu.rays] with x hx t
  have ha : Integrable (fun r => (a • u) (r,x)) (time s) := hx.smul a
  rw [Pi.smul_apply,primitive_eq (hasFiniteIntegral_iff_enorm.mp ha.2),
    primitive_eq (hasFiniteIntegral_iff_enorm.mp hx.2)]
  exact integral_smul a _

theorem output_primitive_neg_rays (hu : Output s u) :
    ∀ᵐ x ∂volume, ∀ t : ℝ, primitive s (-u) (t,x) = (-primitive s u) (t,x) := by
  simpa only [neg_one_smul] using output_primitive_smul_rays hu (-1)

theorem output_primitive_sub_rays (hu : Output s u) (hv : Output s v) :
    ∀ᵐ x ∂volume, ∀ t : ℝ, primitive s (u-v) (t,x) =
      (primitive s u - primitive s v) (t,x) := by
  filter_upwards [hu.rays,hv.rays] with x hx hy t
  have ha : Integrable (fun r => (u-v) (r,x)) (time s) := hx.sub hy
  rw [Pi.sub_apply,primitive_eq (hasFiniteIntegral_iff_enorm.mp ha.2),
    primitive_eq (hasFiniteIntegral_iff_enorm.mp hx.2),
    primitive_eq (hasFiniteIntegral_iff_enorm.mp hy.2)]
  exact integral_sub hx.integrableOn hy.integrableOn

theorem output_primitive_add_ae (hu : Output s u) (hv : Output s v) :
    primitive s (u+v) =ᵐ[slab s] primitive s u + primitive s v :=
  bulk_of_rays (output_primitive_add_rays hu hv)

theorem output_primitive_smul_ae (hu : Output s u) (a : ℝ) :
    primitive s (a • u) =ᵐ[slab s] a • primitive s u :=
  bulk_of_rays (output_primitive_smul_rays hu a)

theorem output_primitive_neg_ae (hu : Output s u) :
    primitive s (-u) =ᵐ[slab s] -primitive s u :=
  bulk_of_rays (output_primitive_neg_rays hu)

theorem output_primitive_sub_ae (hu : Output s u) (hv : Output s v) :
    primitive s (u-v) =ᵐ[slab s] primitive s u - primitive s v :=
  bulk_of_rays (output_primitive_sub_rays hu hv)

theorem output_primitive_add_slice (hu : Output s u) (hv : Output s v) (t : ℝ) :
    (fun x => primitive s (u+v) (t,x)) =ᵐ[volume]
      (fun x => primitive s u (t,x) + primitive s v (t,x)) :=
  (output_primitive_add_rays hu hv).mono fun _ h => h t

private theorem output_of_rays {f : PlaneEvent → E}
    (hi : ∀ᵐ x ∂volume, Integrable (fun t => u (t,x)) (time s))
    (hf : ClassicalPath (s := s) f)
    (he : ∀ᵐ x ∂volume, ∀ t : ℝ, primitive s u (t,x) = f (t,x)) : Output s u := by
  obtain ⟨a,ha,ha'⟩ := hf
  have h (t : Time s) : ⇑(a t) =ᵐ[volume] fun x => primitive s u (t,x) :=
    (ha' t).trans (he.mono fun _ hx => (hx t).symm)
  exact ⟨hi,fun t ht => (Lp.memLp _).ae_eq (h ⟨t,ht⟩),continuous_slice ⟨a,ha,h⟩⟩

theorem output_add (hu : Output s u) (hv : Output s v) : Output s (u+v) :=
  output_of_rays ((hu.rays.and hv.rays).mono fun _ h => h.1.add h.2)
    ((output_classical hu).add (output_classical hv)) (output_primitive_add_rays hu hv)

theorem output_smul (hu : Output s u) (a : ℝ) : Output s (a • u) := by
  obtain ⟨b,hb,he⟩ := output_classical hu
  refine output_of_rays (hu.rays.mono fun _ h => h.smul a) ?_ (output_primitive_smul_rays hu a)
  exact ⟨_,hb.const_smul a,fun t => (Lp.coeFn_smul a _).trans ((he t).const_smul a)⟩

theorem output_neg (hu : Output s u) : Output s (-u) := by
  simpa only [neg_one_smul] using output_smul hu (-1)

theorem output_sub (hu : Output s u) (hv : Output s v) : Output s (u-v) := by
  rw [sub_eq_add_neg]
  exact output_add hu (output_neg hv)

end Curvature.Optical.Bootstrap.Joint
