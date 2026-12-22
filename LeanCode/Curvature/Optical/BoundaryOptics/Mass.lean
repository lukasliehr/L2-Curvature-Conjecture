import Curvature.Optical.BoundaryOptics.Contractions

/-!
# Boundary optics in the normal product

Finish `st:fd096-3:boundary-optics`. The open screen sums coincide
with the two spatial contractions. Their smooth representatives
therefore suffice to take the vacuum evolution to either cap.
-/

open Filter Set Manifold IsManifold Module
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.BoundaryOptics.Input

open NormalFoliation Coarea ClosedData

variable {c : ℝ} (d : Input c) {z : Z} {p : Interior c}

local notation "ι" => ClosedData.includeInterior
local notation "A" => 𝓘(ℝ,Z)

theorem screen_space (v : (d.phase.screen.fibre p).plane) :
    (v.val : Z) = space (v.val : Z).2 := by
  have ht : d.a.metric p (d.a.T p) v.val = 0 :=
    ((d.phase.screen.fibre p).mem.mp v.property).1
  let w : Z := v.val
  let u : TangentSpace A p := space w.2
  have hs : (v.val : TangentSpace A p) =
      w.1 • Data.timeField X p + u := NormalFoliation.split w
  have hv := d.a.orthogonal p.1 p.2 w.2
  rw [leaf_deriv] at hv
  change d.a.metric p (d.a.T p) u = 0 at hv
  rw [hs,map_add,map_smul,smul_eq_mul,d.a.normal_time,hv,add_zero] at ht
  have hw : w.1 = 0 := (mul_eq_zero.mp ht).resolve_right (neg_ne_zero.mpr (d.a.lapse_pos p).ne')
  exact Prod.ext hw rfl

theorem interior_contractions (hp : p ∈ d.region) :
    d.phase.tau p = d.tau (ι p) ∧ d.phase.screen.normSq d.phase.chi p = d.normSq (ι p) := by
  letI := tangent_finite A p
  let S := d.phase.screen.fibre p
  have hS := d.phase.screen.validAt hp
  obtain ⟨e,he⟩ := hS.ortho
  let w := fun i => ((e i).val : Z).2
  have hw (i) : (e i).val = (space (w i) : TangentSpace A p) := d.screen_space (e i)
  have heq (v : X) : d.proj (ι p) v = ∑ i, spatial d.a (ι p) (w i) v • w i := by
    let V := hS.project (space v)
    have hc (i) : e.repr V i = spatial d.a (ι p) (w i) v := by
      rw [← he.coord]
      change S.flat (S.proj (space v)) (e i) = _
      rw [S.proj_pair,hS.symm,hw]
      exact d.G_space (ι p) _ _
    have hs := congrArg S.plane.subtype (e.sum_repr V)
    simp only [map_sum,map_smul,hc] at hs
    change (∑ i, spatial d.a (ι p) (w i) v • (e i).val) =
      (d.phase.screen.fibre p).proj (space v) at hs
    rw [d.proj_interior] at hs
    let L : TangentSpace A p →ₗ[ℝ] X := LinearMap.snd ℝ ℝ X
    have hh := congrArg L hs.symm
    simp only [map_sum,map_smul] at hh
    exact hh
  have hχ (i j) : bilinear (d.phase.chi p) (e i) (e j) =
      d.chi (ι p) (w i) (w j) := by
    rw [hw,hw]
    exact d.chi_interior hp _ _
  obtain ⟨ht,_,hn⟩ := d.phase.screen_sums hp he
  obtain ⟨ht',hn'⟩ := d.contractions (included p) hp w heq
  simp only [hχ] at ht hn
  exact ⟨ht.trans ht'.symm,hn.trans hn'.symm⟩

theorem outgoing_tau (hz : z ∈ slab c) (hr : d.regular z) :
    diff c d.tau z (d.L z) = -d.normSq z - d.defect z * d.tau z := by
  have ht := d.tau_ext hz hr
  have hf := (ht.derivative (unique d.pos)).clm_apply (d.L_ext hz hr) hz
  refine d.extend_eq (F := fun y => diff c d.tau y (d.L y))
    (G := fun y => -d.normSq y - d.defect y * d.tau y) hz hr (hf.regular hz).continuousWithinAt
    (((d.normSq_ext hz hr).regular hz).continuousWithinAt.neg.sub
      (((d.defect_ext hz hr).regular hz).continuousWithinAt.mul
        (ht.regular hz).continuousWithinAt)) ?_
  intro p hp
  have he : d.phase.tau =ᶠ[𝓝 p] d.tau ∘ ι := by
    filter_upwards [d.open_region.mem_nhds hp] with q hq using (d.interior_contractions hq).1
  have hv : d.a.smooth.ricciValue p (d.phase.L p) (d.phase.L p) = 0 := by
    rw [SmoothMetric.ricciValue,d.vacuum p]
    rfl
  obtain ⟨hτ,hχ⟩ := d.interior_contractions hp
  have hh := d.phase.tau_derivative hp
  rw [hv,sub_zero,act,interior_diff (d.tau_ext (included p) hp) he,
    d.L_interior,hχ,d.defect_interior,hτ] at hh
  exact hh

def mass (z : Z) := diff c d.tau z (d.B z) - d.nu z * d.tau z

theorem mass_eq (hz : z ∈ slab c) (hr : d.regular z) :
    d.mass z = -2 * fderiv ℝ (slice d.tau z.1) z.2 (d.N z) - d.normSq z -
      (d.defect z + d.nu z) * d.tau z := by
  rw [mass,d.incoming_diff hz (d.tau_ext hz hr),d.outgoing_tau hz hr]
  ring

/-- All four initial identities. The noncriticality hypothesis uses
only the derivative of the initial scalar on the slice. -/
theorem boundary {x : X} (hx : fderiv ℝ (slice d.u 0) x ≠ 0) :
    let q : Z := (0,x)
    (∀ v w, d.chi q v w =
      -d.b q * sliceHessian (slice (spatial d.a) 0) (slice d.u 0) x (d.proj q v) (d.proj q w) -
        d.k q (d.proj q v) (d.proj q w)) ∧
    (∀ {κ : Type} [Fintype κ] [DecidableEq κ] (e : Basis κ ℝ (d.plane q)),
      Observer.OrthoFrame (d.gamma q) e →
        d.tau q = ∑ i, d.chi q (e i) (e i) ∧
        d.normSq q = ∑ i, ∑ j, d.chi q (e i) (e j) ^ 2) ∧
    d.mass q = -2 * fderiv ℝ (slice d.tau 0) x (d.N q) - d.normSq q -
      (d.defect q + d.nu q) * d.tau q ∧
    diff c d.b q (d.B q) = -d.b q * d.defect q - 2 * fderiv ℝ (slice d.b 0) x (d.N q) := by
  let q : Z := (0,x)
  have hz : q ∈ slab c := mem (left_mem_Icc.mpr d.pos.le)
  have hr : d.regular q := fun h => hx ((d.slice_eq hz).trans h)
  exact ⟨d.chi_eq hz hr,fun _ he => d.screen_contractions hz hr he,
    d.mass_eq hz hr,d.incoming_b hz hr⟩

end Curvature.Optical.BoundaryOptics.Input
