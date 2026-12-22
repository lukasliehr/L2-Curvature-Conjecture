import Curvature.Optical.Acceleration.Comparison
import Curvature.Optical.Acceleration.Raw
import Curvature.Optical.ClosedData.Restriction

/-!
# Transporting the mixed acceleration to a closed product chart

Apply the open identity to projected ambient vectors, writing each
coefficient in a single product chart. All projected terms and the
curvature before decomposition are continuous within the cylinder.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.ClosedData

open NormalFoliation Atlas Coarea
open Chart (Form Lin)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {a c : ℝ} (d : ClosedData a c E M) {χ : OpenPartialHomeomorph M E}
    {p : ℝ × M} {q : times a c × M}

local notation "S" => 𝓘(ℝ,E)
local notation "A" => 𝓘(ℝ,ℝ × E)
local notation "D" => ℝ × E
local notation "W" => cylinder a c E

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

open Tensor (oneFormEquiv)

theorem kappaBar_open_chart (hχ : χ ∈ maximalAtlas S ∞ M) (hq : includeInterior q ∈ d.Ω)
    (hx : q.2 ∈ χ.source) (v : TangentSpace A q) :
    oneFormEquiv _ (d.interior.kappaBar q) v =
      d.kappaBarIn χ (coords χ (includeInterior q)) (linear hχ hx v) := by
  have h := d.kappaBar_coordinates hχ (d.interior_mem hq) hx v
  rw [d.kappaBar_interior hq] at h
  exact h

theorem kP_open_chart (hχ : χ ∈ maximalAtlas S ∞ M) (hq : includeInterior q ∈ d.Ω)
    (hx : q.2 ∈ χ.source) (u v : TangentSpace A q) :
    letI := tangent_finite A q
    bilinear (d.interior.kP q) u v =
      d.kPIn χ (coords χ (includeInterior q)) (linear hχ hx u) (linear hχ hx v) := by
  letI := tangent_finite A q
  have h := d.kP_coordinates hχ (d.interior_mem hq) hx u v
  rw [d.kP_interior hq] at h
  exact h

theorem chi_open_chart (hχ : χ ∈ maximalAtlas S ∞ M) (hq : includeInterior q ∈ d.Ω)
    (hx : q.2 ∈ χ.source) (u v : TangentSpace A q) :
    letI := tangent_finite A q
    bilinear (d.interior.chi q) u v =
      d.chiIn χ (coords χ (includeInterior q)) (linear hχ hx u) (linear hχ hx v) := by
  letI := tangent_finite A q
  have h := d.chi_coordinates hχ (d.interior_mem hq) hx u v
  rw [d.chi_interior hq] at h
  exact h

theorem accelerationError_open (hχ : χ ∈ maximalAtlas S ∞ M) (hq : includeInterior q ∈ d.Ω)
    (hx : q.2 ∈ χ.source) (u v : (d.interior.screen.fibre q).plane) :
    d.accelerationError χ (coords χ (includeInterior q))
      (linear hχ hx u.val) (linear hχ hx v.val) = 0 := by
  letI := tangent_finite A q
  let b := finBasis ℝ D
  let X : TangentField D (times a c × M) := fun _ => (u.val : D)
  have he : X q = u.val := rfl
  have hp := d.interior_mem hq
  have h₁ := d.oneDerivative_open hχ hq hx (d.interior.isForm_kappaBar b)
    (d.kappaBarIn_ext hχ hp hx) (fun _ hw hw' y => d.kappaBar_open_chart hχ hw hw' y) X v
  have h₂ := d.twoDerivative_open hχ hq hx (d.interior.isForm_kP b)
    (d.kPIn_ext hχ hp hx) (fun r hr hr' x y => by
      letI := tangent_finite A r
      rw [← bilinear_apply,d.kP_open_chart hχ hr hr']) d.interior.L u v
  have hc := d.interior.acceleration_raw b hq u v
  have hg := d.interior.screen.gradient_apply b d.interior.kappaBar X
    (p := q) (show X q ∈ (d.interior.screen.fibre q).plane from u.property) v.val
  rw [h₁,he] at hg
  have hL : linear hχ hx (d.interior.L q) = d.LIn χ (coords χ (includeInterior q)) :=
    (d.outgoing.agrees χ hχ q hq hx).symm
  have hT : linear hχ hx (d.ambient.T q) = d.TIn χ (coords χ (includeInterior q)) :=
    (d.timeVector.agrees χ hχ q hq hx).symm
  have hD : linear hχ hx (d.ambient.smooth.vectorDerivative d.interior.L q u.val) =
      d.covIn χ (d.LIn χ) (coords χ (includeInterior q)) (linear hχ hx u.val) :=
    (d.outgoing.open_chart hχ hq hx u.val).symm
  have hd : d.interior.d q = d.dIn χ (coords χ (includeInterior q)) :=
    (d.d_interior hq).symm.trans (d.d_coordinates hχ hp hx)
  rw [hg,h₂,d.kappaBar_open_chart hχ hq hx,d.kappaBar_open_chart hχ hq hx,
    d.kP_open_chart hχ hq hx,d.kP_open_chart hχ hq hx,d.chi_open_chart hχ hq hx,
    ← d.curvature_box hχ hx,hd,hD,hL,hT] at hc
  exact sub_eq_zero.mpr hc

theorem accelerationError_projected (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ d.domain)
    (hx : p.2 ∈ χ.source) (u v : D) :
    let z := coords χ p
    d.accelerationError χ z (d.projIn χ z u) (d.projIn χ z v) = 0 := by
  let B := Ioo a c ∩ (fun t => (t,p.2)) ⁻¹' d.Ω
  have hc : p.1 ∈ closure B := by
    refine (d.isOpen.preimage (continuous_id.prodMk continuous_const)).closure_inter ⟨?_,hp.2⟩
    rw [closure_Ioo d.lt.ne]
    exact hp.1.1
  have ht := (d.accelerationError_continuous hχ hp hx u v).comp (f := fun t => (t,χ p.2))
    (continuousWithinAt_id.prodMk continuousWithinAt_const) (s := B)
    (fun _ hr => mem (Ioo_subset_Icc_self hr.1))
  apply ht.eq_const_of_mem_closure hc
  intro t hr
  let r : times a c × M := (⟨t,hr.1⟩,p.2)
  have hq : includeInterior r ∈ d.Ω := hr.2
  let P := d.interior.screen.validAt (p := r) hq
  let K := linear hχ hx
  have he (w : D) : K (P.project (K.symm w)).val =
      d.projIn χ (coords χ (includeInterior r)) w := by
    rw [Screen.Valid.project_coe,← d.proj_interior hq]
    exact (d.proj_coordinates hχ (d.interior_mem hq) hx (K.symm w)).trans
      (congrArg _ (K.apply_symm_apply w))
  have h := d.accelerationError_open hχ hq hx (P.project (K.symm u)) (P.project (K.symm v))
  change d.accelerationError χ (coords χ (includeInterior r))
    (K (P.project (K.symm u)).val) (K (P.project (K.symm v)).val) = 0 at h
  rw [he,he] at h
  exact h

end Curvature.Optical.ClosedData
