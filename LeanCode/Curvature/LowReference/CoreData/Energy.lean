import Curvature.Initial.SelectedUnscaled
import Curvature.ProductSlab.Completed.CapGraph.Extension
import Curvature.ProductSlab.Completed.CapTrace.Dictionary

/-!
# The common domain of the selected cap map

For step 2 of `st:fd180-2:core`. The order-two energy space of the selected cap map consists of the
pairs in `E₀ = Ḣ¹ × L²` with square integrable second derivatives of the position and first
derivatives of the velocity. This is the intersection `E₀ ∩ E_*` with the completed graph space.
Hence `Q = c_F J₁⁻¹ A` is a linear bijection of `X¹` onto `E₀ ∩ E_*`.
-/

open Filter MeasureTheory Module Set TopologicalSpace
open scoped ENNReal Topology Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace Curvature.LowReference.CapCore

open Angular (Space)
open Initial.CauchyRows (Rows)
open Initial.EnergyComparison (Weak tensor tensor_ae tensor_weak)
open Initial.EnergyMap (E₂ base base_injective intersection finite_iff)
open Initial.Inversion (Data Seed)
open Initial.SelectedUnscaled (equiv₂ lift_forward Q)
open Parabolic.Graph (Field)
open Restart.Completed
open Sobolev (Gradient HasWeakDeriv HasWeakGradient axis)

section Hessian

variable {v : HomOne} {H : Hessians}

/-- The entries of a Hessian array as second partial derivatives of the class. -/
theorem hessian_entries (h : IsHessian v H) :
    FIO.Homogeneous.Hessian v fun j i => entry ℂ j (entry _ i H) := by
  intro j i
  have h₁ : (entry ℂ j (entry _ i H) : Space → ℂ) =ᵐ[volume] fun x => H x i j := by
    filter_upwards [entry_ae j (entry _ i H),entry_ae i H] with x hx hy
    rw [hx,hy]
  exact ((isHessian_iff.mp h i j).perm (List.Perm.swap _ _ _)).congr .rfl
    (ae_restrict_of_ae h₁.symm)

/-- The Hessian array is the weak gradient of the gradient. -/
theorem hessian_weak (h : IsHessian v H) : Weak v.gradient H := by
  have h₁ := tensor_weak (hessian_entries h)
  have h₂ : tensor (fun j i => entry ℂ j (entry _ i H)) = H := by
    refine Lp.ext ?_
    have ha (i j : Fin 3) := tensor_ae (fun j i => entry ℂ j (entry _ i H)) i j
    filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (ha i),
      ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => entry_ae j (entry _ i H),
      ae_all_iff.mpr fun i => entry_ae i H] with x h₁ h₂ h₃
    refine PiLp.ext fun i => PiLp.ext fun j => ?_
    rw [h₁ i j,h₂ i j,h₃ i]
  rwa [h₂] at h₁

/-- The two forms of the condition `D²v ∈ L²`. -/
theorem hessian_finite (v : HomOne) :
    (∃ h, FIO.Homogeneous.Hessian v h) ↔ ∃ H : Hessians, IsHessian v H := by
  constructor
  · rintro ⟨h,hh⟩
    refine ⟨tensor fun j i => h i j,isHessian_iff.mpr fun i j => ?_⟩
    exact (hh i j).congr .rfl (ae_restrict_of_ae (tensor_ae (fun j i => h i j) i j).symm)
  · rintro ⟨H,h⟩
    exact ⟨_,hessian_entries h⟩

end Hessian

section Map

variable (θ : Ioc (0:ℝ) 1)

/-- The part in `E₀` of an element of the intersection. -/
def interBase : Inter θ →ₗ[ℂ] Energy :=
  ((WithLp.fstL 1 ℂ Energy (Graph θ)).comp (interSpace θ).subtypeL).toLinearMap

theorem interBase_apply (z : Inter θ) : interBase θ z = z.1.fst := rfl

theorem interBase_injective : Function.Injective (interBase θ) := by
  intro z w h
  have h₁ : z.1.fst = w.1.fst := h
  have hv : Graph.position z.1.snd = Graph.position w.1.snd :=
    z.2.1.symm.trans ((congrArg (fun y : Energy => y.fst) h₁).trans w.2.1)
  have hs : (z.1.fst.snd : Space → ℂ) = w.1.fst.snd :=
    congrArg (fun y : Energy => (y.snd : Space → ℂ)) h₁
  have hw : Graph.velocity z.1.snd = Graph.velocity w.1.snd := by
    refine FIO.Homogeneous.ext ?_
    rw [← valueL_apply,← valueL_apply]
    exact z.2.2.symm.trans ((EventuallyEq.of_eq hs).trans w.2.2)
  exact Subtype.ext (WithLp.ofLp_injective 1 (Prod.ext h₁ (Graph.ext hv hw)))

/-- The intersection `E₀ ∩ E_*` is the order-two energy space, as sets of pairs. -/
theorem interBase_range : LinearMap.range (interBase θ) = LinearMap.range base.toLinearMap := by
  ext z
  refine Iff.trans ?_ ((intersection z).trans (finite_iff z)).symm
  constructor
  · rintro ⟨y,rfl⟩
    have h₁ : (interBase θ y).fst = Graph.position y.1.snd := y.2.1
    have h₂ : ((interBase θ y).snd : Space → ℂ) =ᵐ[volume] (Graph.velocity y.1.snd).value := by
      rw [← valueL_apply]
      exact y.2.2
    refine ⟨?_,Graph.velocity y.1.snd,h₂.symm⟩
    rw [h₁]
    exact (hessian_finite _).mpr ⟨_,Graph.isHessian _⟩
  · rintro ⟨hh,v,hv⟩
    obtain ⟨H,hH⟩ := (hessian_finite _).mp hh
    refine ⟨⟨WithLp.toLp 1 (z,Graph.mk z.fst v H hH),(Graph.position_mk z.fst v H hH).symm,?_⟩,
      rfl⟩
    change (z.snd : Space → ℂ) =ᵐ[volume] (valueL v : Space → ℂ)
    rw [valueL_apply]
    exact hv.symm

variable {g gbar : Field} {u : Seed} {R₀ : ℝ} {D : Data g gbar u R₀} (r : Rows D 4)

/-- The selected map Q as a linear bijection of `X¹` onto `E₀ ∩ E_*`. -/
def interMap : FIO.X₁ ≃ₗ[ℂ] Inter θ :=
  (equiv₂ r).toLinearEquiv ≪≫ₗ LinearEquiv.ofInjective base.toLinearMap base_injective ≪≫ₗ
    LinearEquiv.ofEq _ _ (interBase_range θ).symm ≪≫ₗ
      (LinearEquiv.ofInjective (interBase θ) (interBase_injective θ)).symm

theorem interMap_base (h : FIO.X₁) : (interMap θ r h).1.fst = Q r (FIO.value h) := by
  have h₁ := (LinearEquiv.ofInjective (interBase θ) (interBase_injective θ)).apply_symm_apply
    (LinearEquiv.ofEq _ _ (interBase_range θ).symm
      (LinearEquiv.ofInjective base.toLinearMap base_injective (equiv₂ r h)))
  exact (congrArg Subtype.val h₁).trans (lift_forward r h)

/-- The position and the velocity of `Q h` in the completed graph space. -/
theorem interMap_parts (h : FIO.X₁) :
    Graph.position (ProductSlab.capMap (interMap θ r) h) = (Q r (FIO.value h)).fst ∧
      ((Q r (FIO.value h)).snd : Space → ℂ) =ᵐ[volume]
        (Graph.velocity (ProductSlab.capMap (interMap θ r) h)).value := by
  have h₀ := interMap_base θ r h
  have h₁ := (interMap θ r h).2.1
  have h₂ := (interMap θ r h).2.2
  rw [valueL_apply] at h₂
  rw [h₀] at h₁ h₂
  exact ⟨h₁.symm,h₂⟩

end Map

end Curvature.LowReference.CapCore
