import Curvature.Initial.Inversion.Annulus
import Curvature.Initial.Inversion.Spaces
import Curvature.Analysis.Operator

/-!
# Spectral pairs and the energy space

Definition 9.12 (`st:operator-b:spectral-spaces`) and Lemma 9.13(a)
(`st:operator-b:spectral-core`). A homogeneous spectral pair stores
the product by the radius. The representative obtained by division
does not have to belong to unweighted L². The null origin is the
only exceptional point in the recovery identity.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology Real ContDiff
noncomputable section

namespace Curvature.FIO.Spectral
open Initial.Inversion (S₀ Dstar)
open Homogeneous (Dot)

abbrev Energy := WithLp 1 (Dot × Scalar)

theorem energy_norm (u : Energy) :
    ‖u‖ = ‖u.fst.gradient‖ + ‖u.snd‖ := by
  rw [Sobolev.Homogeneous.DotH1.norm_gradient,WithLp.prod_norm_eq_of_L1]

theorem energy_weak (u : Energy) :
    Sobolev.HasWeakGradient ⊤ u.fst.value u.fst.gradient :=
  u.fst.weak

structure Weighted where
  stored : H

namespace Weighted

private def equiv : Weighted ≃ H where
  toFun := stored
  invFun := Weighted.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance : NormedAddCommGroup Weighted :=
  letI := equiv.addCommGroup
  NormedAddCommGroup.induced _ _ equiv.addEquiv equiv.injective

instance : InnerProductSpace ℂ Weighted :=
  letI := equiv.module ℂ
  InnerProductSpace.induced (equiv.linearEquiv ℂ)

def scale : Weighted ≃ₗᵢ[ℂ] H where
  toLinearEquiv := equiv.linearEquiv ℂ
  norm_map' _ := rfl

instance complete : CompleteSpace Weighted := scale.toIsometryEquiv.completeSpace

def rep (u : Weighted) (i : Fin 2) (ξ : X) := ‖ξ‖⁻¹ • u.stored i ξ

theorem measurable (u : Weighted) (i : Fin 2) : Measurable (u.rep i) :=
  measurable_norm.inv.smul (Lp.stronglyMeasurable _).measurable

theorem zero_value (u : Weighted) (i : Fin 2) : u.rep i 0 = 0 := by simp [rep]

theorem recover (u : Weighted) (i : Fin 2) :
    ⇑(scale u i) =ᵐ[volume] fun ξ => ‖ξ‖ • u.rep i ξ := by
  filter_upwards [Measure.ae_ne volume (0 : X)] with ξ h
  exact (smul_inv_smul₀ (norm_ne_zero_iff.mpr h) _).symm

theorem represents (u : Weighted) (f : Fin 2 → X → ℂ) :
    (∀ i, u.rep i =ᵐ[volume] f i) ↔
    ∀ i, ⇑(scale u i) =ᵐ[volume] fun ξ => ‖ξ‖ • f i ξ := by
  constructor
  · intro h i
    exact (u.recover i).trans ((h i).mono fun ξ he => congrArg (‖ξ‖ • ·) he)
  · intro h i
    filter_upwards [h i,Measure.ae_ne volume (0:X)] with ξ he hn
    change ‖ξ‖⁻¹ • scale u i ξ = _
    rw [he,inv_smul_smul₀ (norm_ne_zero_iff.mpr hn)]

theorem ext {u v : Weighted} (h : ∀ i, u.rep i =ᵐ[volume] v.rep i) : u = v :=
  scale.injective (PiLp.ext fun i => Lp.ext (((u.represents v.rep).mp h i).trans
    (v.recover i).symm))

theorem mem (u : Weighted) (i : Fin 2) : MemLp (fun ξ => ‖ξ‖ • u.rep i ξ) 2 volume :=
  (Lp.memLp _).ae_eq (u.recover i)

theorem of_rep {f : Fin 2 → X → ℂ} (h : ∀ i, MemLp (fun ξ => ‖ξ‖ • f i ξ) 2 volume) :
    ∃! u : Weighted, ∀ i, u.rep i =ᵐ[volume] f i := by
  let u := Weighted.mk (WithLp.toLp 2 fun i => (h i).toLp _)
  have he := (u.represents f).mpr fun i => (h i).coeFn_toLp
  exact ⟨u,he,fun v hv => ext fun i => (hv i).trans (he i).symm⟩

theorem value_norm (u : Weighted) :
    ‖u‖ ^ 2 = ∑ i, (eLpNorm (fun ξ => ‖ξ‖ • u.rep i ξ) 2 volume).toReal ^ 2 := by
  rw [← scale.norm_map u,PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun i _ => by rw [Lp.norm_def,eLpNorm_congr_ae (u.recover i)]

end Weighted

/-- Use the same intersection as the two-branch graph operator. -/
def weighted : X₁ →L[ℂ] Weighted :=
  Weighted.scale.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp radius

theorem weighted_eq (u : X₁) : Weighted.scale (weighted u) = radius u := by
  exact Weighted.scale.apply_symm_apply _

theorem weighted_rep (u : X₁) (i : Fin 2) :
    (weighted u).rep i =ᵐ[volume] ⇑(value u i) := by
  apply ((weighted u).represents (fun i => ⇑(value u i))).mpr _ i
  rw [weighted_eq]
  exact radius_ae u

theorem intersection (u : H) (v : Weighted) :
    (∃ h : X₁, value h = u ∧ weighted h = v) ↔
      ∀ i, v.rep i =ᵐ[volume] ⇑(u i) := by
  constructor
  · rintro ⟨h,rfl,rfl⟩
    exact weighted_rep h
  intro he
  have hr : Radius u (Weighted.scale v) := (v.represents _).mp he
  let z : X₁ := ⟨WithLp.toLp 2 (u,Weighted.scale v),hr⟩
  exact ⟨z,rfl,Weighted.scale.injective (weighted_eq z)⟩

abbrev Core := Fin 2 → S₀

def entry : S₀ →ₗ[ℂ] Scalar := Dstar.subtype.comp S₀.inclusion

theorem entry_ae (u : S₀) : ⇑(entry u) =ᵐ[volume] u.val := S₀.value_ae u

def ordinary : Core →ₗ[ℂ] H where
  toFun u := WithLp.toLp 2 fun i => entry (u i)
  map_add' u v := PiLp.ext fun i => map_add entry (u i) (v i)
  map_smul' c u := PiLp.ext fun i => map_smul entry c (u i)

def includeCore : Core →ₗ[ℂ] X₁ where
  toFun u := ⟨WithLp.toLp 2 (ordinary u,ordinary fun i => S₀.multiply (u i)),by
    intro i
    exact (entry_ae (S₀.multiply (u i))).trans
      ((entry_ae (u i)).symm.mono fun ξ hξ => congrArg (‖ξ‖ • ·) hξ)⟩
  map_add' u v := by
    apply value_injective
    rw [map_add value]
    exact map_add ordinary u v
  map_smul' c u := by
    apply value_injective
    rw [map_smul value]
    exact map_smul ordinary c u

theorem core_value (u : Core) : value (includeCore u) = ordinary u := rfl

theorem core_radius (u : Core) :
    radius (includeCore u) = ordinary fun i => S₀.multiply (u i) := rfl

def homogeneous : Core →ₗ[ℂ] Weighted := weighted.toLinearMap.comp includeCore

theorem core_injective : Function.Injective ordinary := by
  intro u v he
  funext i
  exact S₀.injective (Subtype.ext (congrArg (fun z : H => z i) he))

theorem core_ae (u : Core) (i : Fin 2) :
    (homogeneous u).rep i =ᵐ[volume] (u i).val :=
  (weighted_rep (includeCore u) i).trans (entry_ae (u i))

end Curvature.FIO.Spectral
