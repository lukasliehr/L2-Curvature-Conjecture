import Curvature.Connection.Temporal.Continuity.Model

/-!
# The coefficient fields of the scalar equations

For `st:connection:temporal-norms:continuity`, step 2. The hypotheses are listed once, for a
predicate on an exponent and a scalar field. For a class of models with a common bound of these
norms, the coefficients `G` and `b` of the leaf Laplacian and their time derivatives are uniformly
bounded paths at the exponents `2 ≤ r ≤ 6`. The derivative `∂ₜE_j` is expanded in the frame, so no
Christoffel symbol and no derivative of the metric is needed.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal ContDiff Topology
noncomputable section

namespace Curvature.Connection.Temporal.Continuity

open Harmonic (X)
open Bel (ChartSmooth)
open Optical.NormalData (Event)
open Coulomb.Window (LpPath)
open FrameAlgebra (temporalFamily)

/-- The slices of f are a continuous path in `L^p` with norms at most K. -/
def Ctl (S : Slab) (K : ℝ≥0) (p : ℝ≥0∞) (f : Event → ℝ) : Prop :=
  LpPath S.J p volume (fun t (x : X) => f (t,x)) ∧
    ∀ t ∈ S.J, eLpNorm (fun x : X => f (t,x)) p volume ≤ K

theorem Ctl.mono {S : Slab} {K K' : ℝ≥0} {p : ℝ≥0∞} {f : Event → ℝ} (h : Ctl S K p f)
    (hK : K ≤ K') : Ctl S K' p f :=
  ⟨h.1,fun t ht => (h.2 t ht).trans (ENNReal.coe_le_coe.mpr hK)⟩

theorem Ctl.unif {D : Type*} {S : D → Slab} {K : ℝ≥0} {p : ℝ≥0∞} {F : D → Event → ℝ}
    (h : ∀ d, Ctl (S d) K p (F d)) : Unif S p F := ⟨fun d => (h d).1,K,fun d => (h d).2⟩

theorem Unif.eventually {D : Type*} {S : D → Slab} {p : ℝ≥0∞} {F : D → Event → ℝ}
    (h : Unif S p F) : ∀ᶠ K : ℝ≥0 in atTop, ∀ d, Ctl (S d) K p (F d) := by
  obtain ⟨K,hK⟩ := h.bound
  filter_upwards [eventually_ge_atTop K] with K' h' d
  exact Ctl.mono ⟨h.path d,hK d⟩ h'

/-- The scalar entries of the hypotheses, read for a predicate on an exponent and a field. -/
structure Model.Given (m : Model) (P : ℝ≥0∞ → (Event → ℝ) → Prop) : Prop where
  lapse : P ⊤ m.n
  inverse : P ⊤ (fun z => (m.n z)⁻¹) ∧ P ⊤ (m.dt fun z => (m.n z)⁻¹)
  metric : ∀ α β, P ⊤ (m.g α β)
  frame : ∀ i α, P ⊤ (m.e i α) ∧ P ⊤ (m.dt (m.e i α))
  frame_part : ∀ i α γ, P 2 (m.dx γ (m.e i α)) ∧ P ⊤ (m.dx γ (m.e i α))
  space : ∀ (i : Fin 3) α β, P 2 (m.A i.succ α β) ∧ P ⊤ (m.A i.succ α β)
  space_dot : ∀ (i : Fin 3) α β, P 2 (m.dt (m.A i.succ α β)) ∧ P ⊤ (m.dt (m.A i.succ α β))
  space_second : ∀ (i : Fin 3) α β, P 2 (m.dt (m.dt (m.A i.succ α β)))
  space_part : ∀ (i : Fin 3) α β γ, P 2 (m.dx γ (m.A i.succ α β)) ∧
    P 2 (m.dx γ (m.dt (m.A i.succ α β)))
  space_hessian : ∀ (i : Fin 3) α β γ η, P 2 (m.dx γ (m.dx η (m.A i.succ α β)))
  accel : ∀ i, P 2 (m.acc i) ∧ P ⊤ (m.acc i)
  accel_dot : ∀ i, P 2 (m.dt (m.acc i)) ∧ P ⊤ (m.dt (m.acc i))
  time : ∀ α β, P 6 (m.A 0 α β) ∧ P 6 (m.dt (m.A 0 α β))
  time_part : ∀ α β γ, P 2 (m.dx γ (m.A 0 α β)) ∧ P ⊤ (m.dx γ (m.A 0 α β))
  time_part_dot : ∀ α β γ, P 2 (m.dx γ (m.dt (m.A 0 α β))) ∧ P ⊤ (m.dx γ (m.dt (m.A 0 α β)))
  time_hessian : ∀ α β γ η, P 2 (m.dx γ (m.dx η (m.A 0 α β))) ∧
    P 2 (m.dx γ (m.dx η (m.dt (m.A 0 α β))))

/-- A class of valid models with a common bound of the hypotheses. -/
structure Bounded {D : Type*} (m : D → Model) (L : Fin 4 → Fin 4 → SignedList temporalFamily)
    (Λ : ℝ) (K : ℝ≥0) : Prop where
  valid : ∀ d, (m d).Valid L Λ
  given : ∀ d, (m d).Given (Ctl (m d).toSlab K)

namespace Bounded

variable {D : Type*} {m : D → Model} {L : Fin 4 → Fin 4 → SignedList temporalFamily} {Λ : ℝ}
  {K : ℝ≥0} {r : ℝ≥0∞} (C : Bounded m L Λ K)
include C

local notation "𝐒" => fun d => Model.toSlab (m d)

theorem lapse : Unif 𝐒 ⊤ fun d => (m d).n := Ctl.unif fun d => (C.given d).lapse

theorem inverse : Rated 𝐒 ⊤ fun d z => ((m d).n z)⁻¹ :=
  ⟨fun d => (C.valid d).smooth_inverse,Ctl.unif fun d => (C.given d).inverse.1,
    Ctl.unif fun d => (C.given d).inverse.2⟩

theorem frame (i α : Fin 3) : Rated 𝐒 ⊤ fun d => (m d).e i α :=
  ⟨fun d => (C.valid d).smooth_e i α,Ctl.unif fun d => ((C.given d).frame i α).1,
    Ctl.unif fun d => ((C.given d).frame i α).2⟩

theorem space (h₂ : 2 ≤ r) (i : Fin 3) (α β : Fin 4) : Rated 𝐒 r fun d => (m d).A i.succ α β :=
  ⟨fun d => (C.valid d).smooth_A _ _ _,
    .between two_ne_zero h₂ le_top (Ctl.unif fun d => ((C.given d).space i α β).1)
      (Ctl.unif fun d => ((C.given d).space i α β).2),
    .between two_ne_zero h₂ le_top (Ctl.unif fun d => ((C.given d).space_dot i α β).1)
      (Ctl.unif fun d => ((C.given d).space_dot i α β).2)⟩

theorem accel (h₂ : 2 ≤ r) (i : Fin 3) : Rated 𝐒 r fun d => (m d).acc i :=
  ⟨fun d => (C.valid d).smooth_acc i,
    .between two_ne_zero h₂ le_top (Ctl.unif fun d => ((C.given d).accel i).1)
      (Ctl.unif fun d => ((C.given d).accel i).2),
    .between two_ne_zero h₂ le_top (Ctl.unif fun d => ((C.given d).accel_dot i).1)
      (Ctl.unif fun d => ((C.given d).accel_dot i).2)⟩

/-- The time derivative and the spatial derivatives of A in `L²`. -/
theorem space_rate (i : Fin 3) (α β : Fin 4) :
    Rated 𝐒 2 fun d => (m d).dt ((m d).A i.succ α β) :=
  ⟨fun d => Slab.der_smooth ((C.valid d).smooth_A _ _ _),
    Ctl.unif fun d => ((C.given d).space_dot i α β).1,
    Ctl.unif fun d => (C.given d).space_second i α β⟩

theorem space_part (i : Fin 3) (α β : Fin 4) (γ : Fin 3) :
    Rated 𝐒 2 fun d => (m d).dx γ ((m d).A i.succ α β) :=
  ⟨fun d => Slab.der_smooth ((C.valid d).smooth_A _ _ _),
    Ctl.unif fun d => ((C.given d).space_part i α β γ).1,
    (Ctl.unif fun d => ((C.given d).space_part i α β γ).2).congr fun d =>
      Slab.der_comm ((C.valid d).smooth_A _ _ _)⟩

/-- The spatial derivatives of A at every exponent up to 6. -/
theorem space_six (h₂ : 2 ≤ r) (h₆ : r ≤ 6) (i : Fin 3) (α β : Fin 4) (γ : Fin 3) :
    Unif 𝐒 r fun d => (m d).dx γ ((m d).A i.succ α β) :=
  .between two_ne_zero h₂ h₆ (C.space_part i α β γ).value
    (.six (C.space_part i α β γ).smooth (C.space_part i α β γ).value fun η =>
      Ctl.unif fun d => (C.given d).space_hessian i α β η γ)

theorem time (α β : Fin 4) : Rated 𝐒 6 fun d => (m d).A 0 α β :=
  ⟨fun d => (C.valid d).smooth_A _ _ _,Ctl.unif fun d => ((C.given d).time α β).1,
    Ctl.unif fun d => ((C.given d).time α β).2⟩

theorem time_dot_part (h₂ : 2 ≤ r) (α β : Fin 4) (γ : Fin 3) :
    Unif 𝐒 r fun d => (m d).dx γ ((m d).dt ((m d).A 0 α β)) :=
  .between two_ne_zero h₂ le_top (Ctl.unif fun d => ((C.given d).time_part_dot α β γ).1)
    (Ctl.unif fun d => ((C.given d).time_part_dot α β γ).2)

theorem time_part (h₂ : 2 ≤ r) (α β : Fin 4) (γ : Fin 3) :
    Rated 𝐒 r fun d => (m d).dx γ ((m d).A 0 α β) :=
  ⟨fun d => Slab.der_smooth ((C.valid d).smooth_A _ _ _),
    .between two_ne_zero h₂ le_top (Ctl.unif fun d => ((C.given d).time_part α β γ).1)
      (Ctl.unif fun d => ((C.given d).time_part α β γ).2),
    (C.time_dot_part h₂ α β γ).congr fun d => Slab.der_comm ((C.valid d).smooth_A _ _ _)⟩

theorem time_hessian (α β : Fin 4) (γ η : Fin 3) :
    Unif 𝐒 2 fun d => (m d).dx γ ((m d).dx η ((m d).A 0 α β)) :=
  Ctl.unif fun d => ((C.given d).time_hessian α β γ η).1

theorem time_dot_hessian (α β : Fin 4) (γ η : Fin 3) :
    Unif 𝐒 2 fun d => (m d).dx γ ((m d).dx η ((m d).dt ((m d).A 0 α β))) :=
  Ctl.unif fun d => ((C.given d).time_hessian α β γ η).2

/-- The temporal connection is bounded. -/
theorem time_top (α β : Fin 4) : Unif 𝐒 ⊤ fun d => (m d).A 0 α β :=
  .top (C.time α β).smooth (C.time α β).value (fun γ => (C.time_part le_rfl α β γ).value)
    (C.time_hessian α β)

/-! ### Spatial derivatives of the coefficients -/

theorem lapse_spaced (h₂ : 2 ≤ r) : Spaced 𝐒 r fun d => (m d).n := by
  have hp : 1 ≤ r := one_le_two.trans h₂
  refine ⟨fun d => (C.valid d).smooth_n,C.lapse,fun α => ?_⟩
  refine Unif.congr (.sum _ hp fun γ _ => .sum _ hp fun i _ => .top_mul hp (.top_mul le_top
    (.top_mul le_top C.lapse (Ctl.unif fun d => (C.given d).metric α γ)) (C.frame i γ).value)
      (C.accel h₂ i).value) fun d z hz => ((C.valid d).lapse_part α z hz).symm

theorem frame_spaced (h₂ : 2 ≤ r) (i α : Fin 3) : Spaced 𝐒 r fun d => (m d).e i α :=
  ⟨fun d => (C.valid d).smooth_e i α,(C.frame i α).value,fun γ =>
    .between two_ne_zero h₂ le_top (Ctl.unif fun d => ((C.given d).frame_part i α γ).1)
      (Ctl.unif fun d => ((C.given d).frame_part i α γ).2)⟩

theorem entry_spaced (h₂ : 2 ≤ r) (h₆ : r ≤ 6) (μ α β : Fin 4) :
    Spaced 𝐒 r fun d => (m d).A μ α β := by
  refine ⟨fun d => (C.valid d).smooth_A _ _ _,?_,fun γ => ?_⟩
  · cases μ using Fin.cases with
    | zero => exact C.time_top α β
    | succ i => exact (C.space le_top i α β).value
  · cases μ using Fin.cases with
    | zero => exact (C.time_part h₂ α β γ).value
    | succ i => exact C.space_six h₂ h₆ i α β γ

/-- The time derivative of the frame has spatial derivatives at the exponents up to 6. -/
theorem frame_dot (h₂ : 2 ≤ r) (h₆ : r ≤ 6) (j β : Fin 3) :
    Spaced 𝐒 r fun d => (m d).dt ((m d).e j β) := by
  have hp : 1 ≤ r := one_le_two.trans h₂
  exact Spaced.congr (.sum _ hp fun k _ => .mul hp (.mul hp (C.lapse_spaced h₂)
    (.add hp (C.entry_spaced h₂ h₆ 0 k.succ j.succ) (C.entry_spaced h₂ h₆ j.succ 0 k.succ)))
      (C.frame_spaced h₂ k β)) fun d z hz => ((C.valid d).frame_dot j β z hz).symm

/-- The first order coefficient b. -/
theorem drift (h₂ : 2 ≤ r) (h₆ : r ≤ 6) (β : Fin 3) : Rated 𝐒 r fun d => (m d).drift β := by
  have hp : 1 ≤ r := one_le_two.trans h₂
  have hd (j : Fin 3) : Rated 𝐒 r fun d => (m d).div j :=
    .sum _ hp fun k _ => C.space h₂ k k.succ j.succ
  have he (j α : Fin 3) : Rated 𝐒 r fun d => (m d).dx α ((m d).e j β) :=
    ⟨fun d => Slab.der_smooth ((C.valid d).smooth_e j β),(C.frame_spaced h₂ j β).part α,
      ((C.frame_dot h₂ h₆ j β).part α).congr fun d => Slab.der_comm ((C.valid d).smooth_e j β)⟩
  exact .sum _ hp fun j _ => .add hp (.mul_top hp (hd j) (C.frame j β))
    (.sum _ hp fun α _ => .top_mul hp (C.frame j α) (he j α))

/-- The inverse metric. -/
theorem metric (h₂ : 2 ≤ r) (α β : Fin 3) : Spaced 𝐒 r fun d => (m d).G α β :=
  .sum _ (one_le_two.trans h₂) fun j _ =>
    .mul (one_le_two.trans h₂) (C.frame_spaced h₂ j α) (C.frame_spaced h₂ j β)

theorem metric_dot (h₂ : 2 ≤ r) (α β : Fin 3) : Unif 𝐒 r fun d => (m d).dt ((m d).G α β) := by
  have hp : 1 ≤ r := one_le_two.trans h₂
  exact Unif.congr (.sum _ hp fun j _ => .sum _ hp fun k _ => .mul_top hp (.top_mul hp C.lapse
    (.add hp (C.space h₂ j 0 k.succ).value (C.space h₂ k 0 j.succ).value))
      (.top_mul le_top (C.frame k α).value (C.frame j β).value))
    fun d z hz => ((C.valid d).inverse_dot α β hz).symm

/-- The difference of the inverse metric and the identity is controlled in `L⁶`. -/
theorem metric_six (α β : Fin 3) :
    Unif 𝐒 6 fun d z => (m d).G α β z - if α = β then 1 else 0 :=
  .decay (fun d => (C.valid d).smooth_G α β) (C.metric le_rfl α β).part _
    fun d t ht => (C.valid d).decay t ht α β

end Bounded

end Curvature.Connection.Temporal.Continuity
