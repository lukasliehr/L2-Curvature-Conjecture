import Curvature.Optical.BoundaryOptics.Basic

/-!
# Interior phase on the noncritical region

For `st:fd096-3:boundary-optics` derive the open optical phase directly
from the eikonal equation. The closed representatives of the time and
space derivatives are compared using the identity product chart.
-/

open Filter Set Manifold IsManifold Module
open scoped ContDiff Manifold Topology Real
noncomputable section

namespace Curvature.Optical.BoundaryOptics

open NormalFoliation Coarea ClosedData

variable {c : ℝ} {p : Interior c}

local notation "A" => 𝓘(ℝ,Z)
local notation "S" => 𝓘(ℝ,X)
local notation "ι" => ClosedData.includeInterior
local notation "ξ" => OpenPartialHomeomorph.refl X

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

theorem included (p : Interior c) : ι p ∈ slab c :=
  mem (Ioo_subset_Icc_self p.1.property)

theorem around (p : Interior c) : slab c ∈ 𝓝 (ι p) :=
  prod_mem_nhds (Icc_mem_nhds p.1.property.1 p.1.property.2) univ_mem

theorem include_continuous : Continuous (ι : Interior c → Z) :=
  (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd

theorem identity_atlas : ξ ∈ maximalAtlas S ∞ X := chart_mem_maximalAtlas (0 : X)

theorem in_box (p : Interior c) : p ∈ (box p.1 ξ).source := by
  rw [box_source]
  exact ⟨mem_univ _,mem_univ _⟩

theorem box_linear (v : TangentSpace A p) :
    Atlas.differential (box_atlas p.1 identity_atlas) (in_box p) v = (v : Z) := by
  rw [box_deriv p.1 identity_atlas, Atlas.differential_apply]
  change ((v : Z).1, mfderiv S S id p.2 (v : Z).2) = _
  rw [mfderiv_id]
  rfl

theorem interior_diff {F : Z → ℝ} {f : Interior c → ℝ}
    (hF : ExtendsAt ∞ (slab c) (ι p) F) (he : f =ᶠ[𝓝 p] F ∘ ι) (v : Z) :
    mvfderiv A f p v = diff c F (ι p) v := by
  have hd := ((hF.regular (included p)).contDiffAt (around p)).differentiableAt (by simp)
  have hc : f =ᶠ[𝓝 p] F ∘ box p.1 ξ := he
  have hh := act_coord (box_atlas p.1 identity_atlas) (in_box p) hc hd (fun _ => v)
  rw [box_linear] at hh
  rw [diff, fderivWithin_of_mem_nhds (around p)]
  exact hh

namespace Input

variable (d : Input c)

def region : Set (Interior c) := {q | d.regular (ι q)}

theorem open_region : IsOpen d.region := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have h := d.regular_near (included p) hp
  rw [nhdsWithin_eq_nhds.mpr (around p)] at h
  exact include_continuous.continuousAt h

theorem u_smooth : ContMDiff A 𝓘(ℝ,ℝ) ∞ (d.u ∘ ι : Interior c → ℝ) := by
  intro p
  have hu := ((d.u_ext _ (included p)).regular (included p)).contDiffAt (around p)
  exact hu.contMDiffAt.comp p
    (contMDiffAt_of_mem_maximalAtlas (box_atlas p.1 identity_atlas) (in_box p))

theorem time_interior (p : Interior c) :
    act d.a.T (d.u ∘ ι) p = d.Tu (ι p) := by
  rw [act, interior_diff (d.u_ext _ (included p)) Filter.EventuallyEq.rfl]
  change diff c d.u (ι p) ((d.a.n (ι p))⁻¹ • time X) = _
  rw [map_smul, smul_eq_mul]
  rfl

theorem gradient_interior (p : Interior c) :
    gradient A d.a.metric (d.u ∘ ι) p =
      ((-d.Tu (ι p) / d.a.n (ι p), grad d.a d.u (ι p)) : Z) := by
  apply d.a.metric_injective p
  ext v
  rw [d.a.smooth.gradient_pairing, interior_diff (d.u_ext _ (included p)) Filter.EventuallyEq.rfl,
    d.a.metric_apply]
  let w : Z := v
  symm
  change -(d.a.n (ι p))^2 * (-d.Tu (ι p)/d.a.n (ι p)) * w.1 +
    spatial d.a (ι p) (grad d.a d.u (ι p)) w.2 = diff c d.u (ι p) w
  rw [d.grad_pair (included p)]
  conv_rhs => rw [NormalFoliation.split w, map_add, map_smul, smul_eq_mul]
  have hn := d.positive _ (included p)
  rw [Tu]
  change _ + diff c d.u (ι p) (space w.2) = _
  field_simp

theorem null (hp : p ∈ d.region) :
    d.a.metric p (gradient A d.a.metric (d.u ∘ ι) p) (gradient A d.a.metric (d.u ∘ ι) p) = 0 := by
  have hn := d.positive _ (included p)
  have hu := d.Tu_pos (included p) hp
  have hs : spatial d.a (ι p) (grad d.a d.u (ι p)) (grad d.a d.u (ι p)) =
      d.Tu (ι p)^2 := by
    rw [d.length (included p)] at hu ⊢
    exact (Real.sq_sqrt (Real.sqrt_pos.mp hu).le).symm
  rw [d.gradient_interior, d.a.metric_apply]
  change -(d.a.n (ι p))^2 * (-d.Tu (ι p)/d.a.n (ι p)) * (-d.Tu (ι p)/d.a.n (ι p)) +
    spatial d.a (ι p) (grad d.a d.u (ι p)) (grad d.a d.u (ι p)) = 0
  rw [hs]
  field_simp
  ring

def phase : Phase d.a d.region where
  dimension := by rw [finrank_prod, finrank_self, finrank_euclideanSpace_fin]; decide
  isOpen := d.open_region
  u := d.u ∘ ι
  smooth := d.u_smooth.contMDiffOn
  null _ hp := d.null hp
  regular p hp := by
    intro he
    have hh := (d.Tu_pos (included p) hp).trans_eq (d.time_interior p).symm
    rw [act, he, zero_apply] at hh
    exact lt_irrefl _ hh
  positive p hp := (d.Tu_pos (included p) hp).trans_eq (d.time_interior p).symm

theorem b_interior (p : Interior c) : d.phase.b p = d.b (ι p) :=
  congrArg Inv.inv (d.time_interior p)

theorem T_interior (p : Interior c) : d.a.T p = d.T (ι p) := rfl

theorem N_interior (p : Interior c) : d.phase.N p = space (d.N (ι p)) := by
  change (-d.phase.b p) • (gradient A d.a.metric (d.u ∘ ι) p +
    act d.a.T (d.u ∘ ι) p • d.a.T p) = _
  rw [d.gradient_interior, d.b_interior, d.time_interior, d.T_interior]
  change (-d.b (ι p)) • (((-d.Tu (ι p) / d.a.n (ι p), grad d.a d.u (ι p)) : Z) +
    d.Tu (ι p) • (d.a.n (ι p))⁻¹ • time X) = _
  simp [space, time, N, div_eq_mul_inv]

theorem L_interior (p : Interior c) : d.phase.L p = d.L (ι p) :=
  congrArg₂ (· + ·) (d.T_interior p) (d.N_interior p)

theorem B_interior (p : Interior c) : d.phase.Lbar p = d.B (ι p) :=
  congrArg₂ (· - ·) (d.T_interior p) (d.N_interior p)

end Input
end Curvature.Optical.BoundaryOptics
