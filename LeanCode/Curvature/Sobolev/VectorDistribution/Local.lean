import Curvature.Sobolev.VectorDistribution.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Locally integrable classes and their topology

The domain consists of a.e. classes on the original Borel volume.
Its topology is induced by all compact restrictions into L¹. We prove
the corresponding seminorm convergence criterion for arbitrary nets.
-/

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal ContDiff Topology Distributions

namespace Curvature.Sobolev.VectorDistribution

variable {d : ℕ} {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

variable (d 𝕜 E)

def localModule : Submodule 𝕜 (Domain d →ₘ[volume] E) where
  carrier := {u : Domain d →ₘ[volume] E | LocallyIntegrable (u : Domain d → E) volume}
  zero_mem' := locallyIntegrable_zero.congr AEEqFun.coeFn_zero.symm
  add_mem' {u v} hu hv := (LocallyIntegrable.add hu hv).congr (AEEqFun.coeFn_add u v).symm
  smul_mem' c u hu := (LocallyIntegrable.smul hu c).congr (AEEqFun.coeFn_smul c u).symm

abbrev L1Loc := ↥(localModule d 𝕜 E)

abbrev CompactSet := {K : Set (Domain d) // IsCompact K}

variable {d 𝕜 E}

namespace L1Loc

def repr (u : L1Loc d 𝕜 E) := ⇑u.val

theorem locallyIntegrable (u : L1Loc d 𝕜 E) : LocallyIntegrable u.repr := u.property

def ofFunction (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 E]
    {f : Domain d → E} (hf : LocallyIntegrable f) : L1Loc d 𝕜 E :=
  ⟨AEEqFun.mk f hf.aestronglyMeasurable, hf.congr (AEEqFun.coeFn_mk _ _).symm⟩

theorem repr_ofFunction (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 E]
    {f : Domain d → E} (hf : LocallyIntegrable f) :
    (ofFunction 𝕜 hf).repr =ᵐ[volume] f := AEEqFun.coeFn_mk _ _

theorem ext {u v : L1Loc d 𝕜 E} (he : u.repr =ᵐ[volume] v.repr) : u = v :=
  Subtype.ext (AEEqFun.ext he)

theorem repr_zero : (0 : L1Loc d 𝕜 E).repr =ᵐ[volume] 0 := AEEqFun.coeFn_zero

theorem repr_add (u v : L1Loc d 𝕜 E) : (u+v).repr =ᵐ[volume] u.repr + v.repr :=
  AEEqFun.coeFn_add _ _

theorem repr_smul (c : 𝕜) (u : L1Loc d 𝕜 E) : (c • u).repr =ᵐ[volume] c • u.repr :=
  AEEqFun.coeFn_smul c _

theorem repr_sub (u v : L1Loc d 𝕜 E) : (u-v).repr =ᵐ[volume] u.repr - v.repr :=
  AEEqFun.coeFn_sub _ _

theorem restrict_mem (u : L1Loc d 𝕜 E) (K : CompactSet d) :
    MemLp u.repr 1 (volume.restrict K.val) :=
  memLp_one_iff_integrable.mpr (u.locallyIntegrable.integrableOn_isCompact K.property)

def restrictions : L1Loc d 𝕜 E →ₗ[𝕜] ∀ K : CompactSet d, Lp E 1 (volume.restrict K.val) where
  toFun u K := (u.restrict_mem K).toLp _
  map_add' u v := by
    funext K
    apply Lp.ext
    apply ((u+v).restrict_mem K).coeFn_toLp.trans
    apply EventuallyEq.trans _ (Lp.coeFn_add _ _).symm
    exact EventuallyEq.trans (ae_restrict_of_ae (repr_add u v))
      ((u.restrict_mem K).coeFn_toLp.symm.add (v.restrict_mem K).coeFn_toLp.symm)
  map_smul' c u := by
    funext K
    apply Lp.ext
    apply ((c • u).restrict_mem K).coeFn_toLp.trans
    apply EventuallyEq.trans _ (Lp.coeFn_smul c _).symm
    exact EventuallyEq.trans (ae_restrict_of_ae (repr_smul c u))
      ((u.restrict_mem K).coeFn_toLp.symm.const_smul c)

instance : TopologicalSpace (L1Loc d 𝕜 E) :=
  TopologicalSpace.induced (restrictions (d := d) (𝕜 := 𝕜) (E := E)) inferInstance

theorem inducing : Topology.IsInducing (restrictions (d := d) (𝕜 := 𝕜) (E := E)) :=
  ⟨rfl⟩

instance : IsTopologicalAddGroup (L1Loc d 𝕜 E) :=
  topologicalAddGroup_induced (restrictions (d := d) (𝕜 := 𝕜) (E := E))

instance : ContinuousSMul 𝕜 (L1Loc d 𝕜 E) :=
  continuousSMul_induced (restrictions (d := d) (𝕜 := 𝕜) (E := E))

theorem restrict_norm (u : L1Loc d 𝕜 E) (K : CompactSet d) :
    ‖restrictions u K‖ = ∫ x in K.val, ‖u.repr x‖ := by
  rw [L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [(u.restrict_mem K).coeFn_toLp] with x hx using congrArg norm hx

theorem tendsto_iff {ι : Type*} {l : Filter ι} {u : ι → L1Loc d 𝕜 E} {v : L1Loc d 𝕜 E} :
    Tendsto u l (𝓝 v) ↔ ∀ K : CompactSet d,
      Tendsto (fun i ↦ ∫ x in K.val, ‖(u i - v).repr x‖) l (𝓝 0) := by
  rw [inducing.tendsto_nhds_iff, tendsto_pi_nhds]
  apply forall_congr'
  intro K
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [← restrict_norm, map_sub, Function.comp_apply, Pi.sub_apply]

end L1Loc
end Curvature.Sobolev.VectorDistribution
