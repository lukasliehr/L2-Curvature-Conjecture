import Curvature.Geometry.MaximalSlab.Geometry

/-!
# Affine changes of the physical clock

Use `(t-c)/r` with arbitrary centre and positive factor. This covers
translation to a forward time and the rescaling centred on a leaf.
The adjusted clock gradient is multiplied by `r`; the lapse is unchanged.

See `st:global-maximal:slab`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.MaximalSlab

open Harmonic (X volumeMeasure)
open Temporal (Leaf inclusion Orbit)

local notation "A" => 𝓡∂ 4
local notation "R" => 𝓘(ℝ,ℝ)
local notation "S" => 𝓘(ℝ,X)
local notation "E₄" => EuclideanSpace ℝ (Fin 4)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] {g : BilinearField A M}
    {J : Time.Domain} {t : M → ℝ} {a b : ℝ} {o : DivCurl.TimeOrientation A g}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)]
    (h : MaximalSlab g J t a b o)

def scaleClock (t : M → ℝ) (c r : ℝ) (p : M) := (t p - c) / r

variable (c : ℝ) {r : ℝ} (hr : 0 < r)

def times : Time.Domain where
  carrier := Icc ((a-c)/r) ((b-c)/r)
  connected := ordConnected_Icc
  proper := by
    have H := div_lt_div_of_pos_right (sub_lt_sub_right h.lt c) hr
    exact ⟨_,left_mem_Icc.mpr H.le,_,right_mem_Icc.mpr H.le,H⟩

theorem mem_times {u : ℝ} :
    u ∈ (h.times c hr).carrier ↔ c + r*u ∈ J.carrier := by
  rw [h.interval,mem_Icc]
  change ((a-c)/r ≤ u ∧ u ≤ (b-c)/r) ↔ _
  rw [div_le_iff₀ hr,le_div_iff₀ hr]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

def index : J ≃o h.times c hr where
  toFun s := ⟨(s.val - c)/r,by
    rw [h.mem_times,show c + r*((s.val-c)/r) = s.val by field_simp; ring]
    exact s.property⟩
  invFun u := ⟨c + r*u.val,(h.mem_times c hr).mp u.property⟩
  left_inv s := Subtype.ext (by dsimp; field_simp; ring)
  right_inv u := Subtype.ext (by dsimp; field_simp; ring)
  map_rel_iff' := by
    intro x y
    change (x.val - c)/r ≤ (y.val-c)/r ↔ x.val ≤ y.val
    rw [div_le_div_iff_of_pos_right hr,sub_le_sub_iff_right]

theorem times_range : range (scaleClock t c r) = (h.times c hr).carrier := by
  ext u
  rw [h.mem_times,← h.onto]
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨p,by unfold scaleClock; field_simp; ring⟩
  · rintro ⟨p,hp⟩
    exact ⟨p,by rw [scaleClock,hp]; field_simp; ring⟩

theorem predicate (u : h.times c hr) :
    (fun p => scaleClock t c r p = u.val) =
      fun p => t p = ((h.index c hr).symm u).val := by
  funext p
  apply propext
  change (t p - c)/r = u.val ↔ t p = c+r*u.val
  rw [div_eq_iff hr.ne']
  constructor <;> intro H <;> linarith

include h in
theorem smooth_scaleClock (r : ℝ) : SmoothScalar A (scaleClock t c r) := by
  intro p q hp
  obtain ⟨f,U,H⟩ := h.clock p q hp
  refine ⟨fun y => (f y - c)/r,U,H.isOpen,H.mem,
    (H.smooth.sub contDiffOn_const).div_const r,fun z hz hu => ?_⟩
  rw [H.agrees z hz hu]
  rfl

include h in
theorem d_scaleClock (r : ℝ) (p : M) (v : TangentSpace A p) :
    mvfderiv A (scaleClock t c r) p v = mvfderiv A t p v / r := by
  let f := fun u : ℝ => (u-c)/r
  have hd : HasDerivAt f (1/r) (t p) :=
    ((hasDerivAt_id' (t p)).sub_const c).div_const r
  have He := mfderiv_comp p hd.differentiableAt.mdifferentiableAt (h.clock.mdifferentiable p)
  rw [mfderiv_eq_fderiv,hd.hasFDerivAt.fderiv] at He
  refine (DFunLike.congr_fun He v).trans ?_
  change mvfderiv A t p v • (1/r : ℝ) = _
  rw [smul_eq_mul,one_div,div_eq_mul_inv]

include h hr

theorem gradient_scale (p : M) :
    gradient A ((r^2)⁻¹ • g) (scaleClock t c r) p = r • gradient A g t p := by
  symm
  apply (h.metric.rescale hr).toSmoothMetric.gradient_unique
  intro u
  rw [h.d_scaleClock]
  change (r^2)⁻¹ * g p (r • gradient A g t p) u = _
  rw [map_smul (g p),smul_apply,smul_eq_mul,h.metric.gradient_pairing]
  field_simp

theorem clockSquare_scale (p : M) :
    clockSquare A ((r^2)⁻¹ • g) (scaleClock t c r) p = clockSquare A g t p := by
  rw [clockSquare,h.gradient_scale c hr]
  exact Observer.scaled_pair (g p).toBilinForm hr _ _

theorem lapse_scale (p : M) :
    lapse A ((r^2)⁻¹ • g) (scaleClock t c r) p = lapse A g t p := by
  rw [lapse,h.clockSquare_scale c hr]
  rfl

theorem normal_scale (p : M) :
    normal A ((r^2)⁻¹ • g) (scaleClock t c r) p = r • normal A g t p := by
  rw [normal,h.gradient_scale c hr,h.lapse_scale c hr,smul_comm]
  rfl

theorem velocity_scale (p : M) :
    normalVelocity A ((r^2)⁻¹ • g) (scaleClock t c r) p = r • normalVelocity A g t p := by
  rw [normalVelocity,h.normal_scale c hr,h.lapse_scale c hr,smul_comm]
  rfl

theorem flat_normal_scale (p : M) :
    ((r^2)⁻¹ • g) p (normal A ((r^2)⁻¹ • g) (scaleClock t c r) p) =
      r⁻¹ • g p (normal A g t p) := by
  ext v
  rw [h.normal_scale c hr]
  change (r^2)⁻¹ * g p (r • normal A g t p) v = r⁻¹ * g p (normal A g t p) v
  rw [map_smul (g p),smul_apply,smul_eq_mul]
  field_simp

theorem observer_scale (p : M) :
    Observer.form (((r^2)⁻¹ • g) p).toBilinForm
      (normal A ((r^2)⁻¹ • g) (scaleClock t c r) p) =
        (r^2)⁻¹ • Observer.form (g p).toBilinForm (normal A g t p) := by
  rw [h.normal_scale c hr]
  exact Observer.scaled_form (g p).toBilinForm hr (normal A g t p)

theorem past_scale (p : M) :
    (o.rescale hr).future p (-gradient A ((r^2)⁻¹ • g) (scaleClock t c r) p) := by
  rw [h.gradient_scale c hr]
  change o.future p _
  rw [h.future_iff,← smul_neg]
  have hs : g p (-gradient A g t p) (-gradient A g t p) < 0 :=
    ((h.future_iff _ _).mp (h.past p)).2
  unfold Timelike
  rw [map_smul (g p),smul_apply,map_smul,smul_eq_mul,smul_eq_mul]
  exact ⟨mul_neg_of_pos_of_neg hr (mul_neg_of_pos_of_neg hr hs),mul_neg_of_pos_of_neg hr hs⟩

end Curvature.MaximalSlab
