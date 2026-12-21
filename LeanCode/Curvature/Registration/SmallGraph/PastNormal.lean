import Curvature.Registration.SmallGraph.Past

/-!
# Normals and second forms on the one-sided model

For `st:fe001-1:graphs` the reference normal extends through the
face before restricting it to the past. Its pullback is smooth in
the boundary chart. Transporting its covariant derivative therefore
identifies the second form, including at the zero level.
-/

open Filter Module Set IsManifold Manifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration.SmallGraph

open Harmonic (X)
open Scalar (Target)
open Sobolev (axis)
open Einstein.Cap (Half Face)

local notation "S" => 𝓘(ℝ,X)
local notation "I" => (𝓡∂ 4)
local notation "D₄" => 𝓘(ℝ,Target)

namespace Past

variable {V : Opens Target} {R : Reference V}

def field (R : Reference V) (q : region V) : TangentSpace I q := -R.T (into q)

theorem field_push (R : Reference V) (q : region V) :
    mfderiv I D₄ into q (field R q) = R.T (into q) := by
  rw [into_deriv]
  exact neg_neg _

variable (hy : ⇑R.y = Subtype.val) (hu : R.y.source = univ)
    (ht : ∀ q, R.o.future q (axis 0))

include ht in
def orientation : DivCurl.TimeOrientation I (pull R.g) where
  future q v := R.o.future (into q) (mfderiv I D₄ into q v)
  local_reference p := by
    refine ⟨_,_,isOpen_extChartAt_source p,mem_extChartAt_source p,
      Coarea.TemporalSlab.constant_field_smooth p (-(axis 0 : Target)),fun q hq => ?_⟩
    have hh : mfderiv I D₄ into q ((chartD I p q).inverse (-(axis 0 : Target))) = axis 0 := by
      rw [into_deriv,← chartD_apply p q ((chartD I p q).inverse _),
        (chartD_invertible I hq).self_apply_inverse]
      exact neg_neg (axis 0 : Target)
    have hn := (DivCurl.TimeOrientation.future_iff_reference R.metric (ht (into q))
      (axis 0)).mp (ht _)
    refine ⟨?_,fun v => ?_⟩
    · rw [Timelike,pull,inducedField_apply,hh]
      exact hn.1
    · rw [DivCurl.TimeOrientation.future_iff_reference R.metric (ht (into q)),
        Timelike,Timelike,pull,inducedField_apply,inducedField_apply,hh]

include hy hu

theorem T_eq (p : V) : R.T p = R.ν p.val := by
  have hp : p ∈ R.y.source := by rw [hu]; exact mem_univ _
  have hh := R.T_chart hp
  rw [Atlas.differential_apply,hy] at hh
  exact (ambient_chartD p p (R.T p)).symm.trans hh

theorem T_smooth : SmoothField D₄ R.T := by
  intro p a _
  have hp : p ∈ R.y.source := by rw [hu]; exact mem_univ _
  refine ⟨R.ν,R.V,R.V_open,?_,R.ν_smooth,?_⟩
  · have hh := R.y.map_source hp
    rw [hy] at hh
    exact hh
  · intro y h
    obtain ⟨q,hq,rfl⟩ := (extChartAt D₄ a).surjOn h.1
    rw [vectorEntry_apply hq,ambient_chartD]
    exact (T_eq hy hu q).symm

theorem field_smooth : SmoothField I (field R) := by
  intro p a _
  let D := (fun z : Target => -z) ⁻¹' R.V
  have hp : into p ∈ R.y.source := by rw [hu]; exact mem_univ _
  have hd : IsOpen D := R.V_open.preimage continuous_id.neg
  refine ⟨fun z => -R.ν (-z),D,hd,?_,
    (R.ν_smooth.comp contDiffOn_id.neg (fun _ hx => hx)).neg,?_⟩
  · have hh := R.y.map_source hp
    rw [hy] at hh
    exact hh
  · intro y h
    obtain ⟨q,hq,rfl⟩ := (extChartAt I a).surjOn h.1
    rw [vectorEntry_apply hq,chartD_apply,field,T_eq hy hu]
    rfl

theorem second_pullback {N : Type*} [TopologicalSpace N] [ChartedSpace X N]
    {j : N → region V} {q : N} (hj : MDifferentiableAt S I j q)
    (v w : TangentSpace S q) :
    Hypersurface.secondForm S I (lorentzian R.metric).toSmoothMetric j (fun z => field R (j z))
        q v w =
      inducedField S D₄ (into ∘ j) R.k q v w := by
  have hd := (into_smooth (V := V)).mdifferentiable (by simp)
  have he := (lorentzian R.metric).toSmoothMetric.vectorDerivative_map R.metric.toSmoothMetric
    hd extensions rfl (fun _ _ _ => rfl) (field_smooth hy hu) (T_smooth hy hu)
    (field_push R) (j q) (mfderiv S I j q v)
  rw [Hypersurface.secondForm_apply,(lorentzian R.metric).toSmoothMetric.derivativeAlong_restrict
    hj (field_smooth hy hu),inducedField_apply,R.k_apply,mfderiv_comp _ (hd _) hj]
  exact congrArg (fun z => -R.g (into (j q)) z
    (mfderiv I D₄ into (j q) (mfderiv S I j q w))) he

end Past
end Curvature.Registration.SmallGraph
