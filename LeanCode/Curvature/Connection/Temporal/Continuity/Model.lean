import Curvature.Connection.Classes.TemporalBound
import Curvature.Connection.Temporal.Continuity.Energy

/-!
# Scalar model of a normal product

For `st:connection:temporal-norms:continuity`. The lapse, the volume density, the metric, the frame,
the lowered connection entries and the acceleration of a normal product in its spatial coordinates
are scalar fields on a slab. The model records the identities between them that the proof uses. They
give the scalar equation of each entry of `A₀`, its time derivative, and the divergence form of the
operator. No manifold occurs here, so the constants depend on the model alone.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Connection.Temporal.Continuity

open Harmonic (X)
open Bel (ChartSmooth)
open Optical.NormalData (Event)
open FrameAlgebra (temporalFamily)
open Family (conn)

namespace Slab

variable {S : Slab} {G : Fin 3 → Fin 3 → Event → ℝ} {b : Fin 3 → Event → ℝ} {Z : Event → ℝ}

theorem op_smooth (hG : ∀ α β, ChartSmooth S.Ω (G α β)) (hb : ∀ β, ChartSmooth S.Ω (b β))
    (hZ : ChartSmooth S.Ω Z) : ChartSmooth S.Ω (S.op G b Z) :=
  (ChartSmooth.sum _ fun α _ => .sum _ fun β _ =>
    (hG α β).mul (der_smooth (der_smooth hZ))).add
      (.sum _ fun β _ => (hb β).mul (der_smooth hZ))

/-- The time derivative of `L Z` is `L ∂ₜZ` with the additional terms `∂ₜG : D²Z + ∂ₜb · DZ`. -/
theorem op_dot (hG : ∀ α β, ChartSmooth S.Ω (G α β)) (hb : ∀ β, ChartSmooth S.Ω (b β))
    (hZ : ChartSmooth S.Ω Z) : EqOn (S.dt (S.op G b Z)) (fun z => S.op G b (S.dt Z) z +
      S.op (fun α β => S.dt (G α β)) (fun β => S.dt (b β)) Z z) S.Ω := by
  intro z hz
  have h₁ (β : Fin 3) : EqOn (S.dt (S.dx β Z)) (S.dx β (S.dt Z)) S.Ω := der_comm hZ
  have h₂ (α β : Fin 3) : S.dt (S.dx α (S.dx β Z)) z = S.dx α (S.dx β (S.dt Z)) z :=
    (der_comm (der_smooth hZ) hz).trans (der_congr (h₁ β) hz)
  have t₂ (α β : Fin 3) : ChartSmooth S.Ω fun y => G α β y * S.dx α (S.dx β Z) y :=
    (hG α β).mul (der_smooth (der_smooth hZ))
  have t₁ (β : Fin 3) : ChartSmooth S.Ω fun y => b β y * S.dx β Z y := (hb β).mul (der_smooth hZ)
  have e₂ : S.dt (fun y => ∑ α, ∑ β, G α β y * S.dx α (S.dx β Z) y) z =
      ∑ α, ∑ β, (S.dt (G α β) z * S.dx α (S.dx β Z) z +
        G α β z * S.dx α (S.dx β (S.dt Z)) z) := by
    refine (der_sum _ (fun α _ => .sum _ fun β _ => t₂ α β) hz).trans
      (Finset.sum_congr rfl fun α _ => (der_sum _ (fun β _ => t₂ α β) hz).trans
        (Finset.sum_congr rfl fun β _ => (der_mul (hG α β) (der_smooth (der_smooth hZ)) hz).trans
          (congrArg (fun r => S.dt (G α β) z * S.dx α (S.dx β Z) z + G α β z * r) (h₂ α β))))
  have e₁ : S.dt (fun y => ∑ β, b β y * S.dx β Z y) z =
      ∑ β, (S.dt (b β) z * S.dx β Z z + b β z * S.dx β (S.dt Z) z) := by
    exact (der_sum _ (fun β _ => t₁ β) hz).trans (Finset.sum_congr rfl fun β _ =>
      (der_mul (hb β) (der_smooth hZ) hz).trans
        (congrArg (fun r => S.dt (b β) z * S.dx β Z z + b β z * r) (h₁ β hz)))
  refine ((der_add (.sum _ fun α _ => .sum _ fun β _ => t₂ α β) (.sum _ fun β _ => t₁ β) hz).trans
    (congrArg₂ (· + ·) e₂ e₁)).trans ?_
  simp only [op,Finset.sum_add_distrib]
  ring

end Slab

/-- The coefficients of a normal product in its spatial coordinates. Here `g α β` is the metric,
`e i α` the component `E_i^α`, `A μ α β` the lowered connection entry and `acc` the acceleration. -/
structure Model extends Slab where
  n : Event → ℝ
  ρ : Event → ℝ
  g : Fin 3 → Fin 3 → Event → ℝ
  e : Fin 3 → Fin 3 → Event → ℝ
  A : Fin 4 → Fin 4 → Fin 4 → Event → ℝ
  acc : Fin 3 → Event → ℝ

namespace Model

variable (m : Model)

/-- The inverse metric as the sum of the squares of the frame. -/
def G (α β : Fin 3) (z : Event) : ℝ := ∑ j, m.e j α z * m.e j β z

/-- The frame derivative `e_i`. -/
def along (i : Fin 3) (f : Event → ℝ) (z : Event) : ℝ := ∑ α, m.e i α z * m.dx α f z

/-- The normal derivative `T`. -/
def normal (f : Event → ℝ) (z : Event) : ℝ := (m.n z)⁻¹ * m.dt f z

/-- The divergence of a frame field. -/
def div (j : Fin 3) (z : Event) : ℝ := ∑ k : Fin 3, m.A k.succ k.succ j.succ z

/-- The first order coefficient of the leaf Laplacian. -/
def drift (β : Fin 3) (z : Event) : ℝ :=
  ∑ j, (m.div j z * m.e j β z + ∑ α, m.e j α z * m.dx α (m.e j β) z)

/-- The entries of the mixed matrices `A_μ`. -/
def U (μ α β : Fin 4) (z : Event) : ℝ := sign α * m.A μ α β z

/-! ### The products of the source -/

/-- The entries of `A` and `a`. -/
def pot : FrameAlgebra.pot.Index → Event → ℝ
  | .inl b => m.U b.1.succ b.2.1 b.2.2
  | .inr i => m.acc i

/-- The entries of `dA`, `TA` and `dA₀`. -/
def der₁ : FrameAlgebra.der.Index → Event → ℝ
  | .inl (.inl b) => m.along b.1 (m.U b.2.1.succ b.2.2.1 b.2.2.2)
  | .inl (.inr b) => m.normal (m.U b.1.succ b.2.1 b.2.2)
  | .inr b => m.along b.1 (m.U 0 b.2.1 b.2.2)

/-- The entries of the full connection. -/
def connection : conn.Index → Event → ℝ
  | .inl b => m.U b.1.succ b.2.1 b.2.2
  | .inr b => m.U 0 b.1 b.2

/-- The products in the signed lists. -/
def generator : temporalFamily.Index → Event → ℝ
  | .inl b => fun z => m.pot b.1 z * m.der₁ b.2 z
  | .inr b => fun z => m.pot b.1.1 z * m.pot b.1.2 z * m.connection b.2 z

/-- The value of a signed list. -/
def signed (L : SignedList temporalFamily) (z : Event) : ℝ :=
  (L.map fun x => ((x.1 : ℤ) : ℝ) * m.generator x.2 z).sum

/-- The identities and the pointwise bounds of a normal product with ellipticity ratio Λ. The lists
L are those of `st:connection:A0`(c). -/
structure Valid (L : Fin 4 → Fin 4 → SignedList temporalFamily) (Λ : ℝ) : Prop where
  ratio : 1 ≤ Λ
  smooth_n : ChartSmooth m.Ω m.n
  smooth_ρ : ChartSmooth m.Ω m.ρ
  smooth_g : ∀ α β, ChartSmooth m.Ω (m.g α β)
  smooth_e : ∀ i α, ChartSmooth m.Ω (m.e i α)
  smooth_A : ∀ μ α β, ChartSmooth m.Ω (m.A μ α β)
  smooth_acc : ∀ i, ChartSmooth m.Ω (m.acc i)
  lapse_pos : ∀ z ∈ m.Ω, 0 < m.n z
  skew : ∀ α β, ∀ z ∈ m.Ω, m.A 0 α β z = -m.A 0 β α z
  lapse_part : ∀ α, ∀ z ∈ m.Ω,
    m.dx α m.n z = ∑ γ, ∑ i, m.n z * m.g α γ z * m.e i γ z * m.acc i z
  frame_dot : ∀ j β, ∀ z ∈ m.Ω, m.dt (m.e j β) z =
    ∑ k, m.n z * (m.A 0 k.succ j.succ z + m.A j.succ 0 k.succ z) * m.e k β z
  divergence : ∀ j, ∀ z ∈ m.Ω, ∑ α, m.dx α (fun y => m.ρ y * m.e j α y) z = m.ρ z * m.div j z
  source : ∀ α β, ∀ z ∈ m.Ω, ∑ i, m.along i (m.along i (m.A 0 α β)) z +
    ∑ l, m.div l z * m.along l (m.A 0 α β) z = sign α * m.signed (L α β) z
  density : ∀ t ∈ m.J, ∀ x : X, |m.ρ (t,x)| ≤ Λ ^ (3/2 : ℝ)
  lower : ∀ t ∈ m.J, ∀ x v : X,
    Λ ^ (-5/2 : ℝ) * ‖v‖ ^ 2 ≤ ⟪euclideanOperator (fluxMatrix m.ρ m.G (t,x)) v,v⟫
  upper : ∀ t ∈ m.J, ∀ x : X,
    ‖euclideanOperator (fluxMatrix m.ρ m.G (t,x))‖ ≤ Λ ^ (5/2 : ℝ)
  decay : ∀ t ∈ m.J, ∀ α β,
    Tendsto (fun x : X => m.G α β (t,x)) (cocompact X) (𝓝 (if α = β then 1 else 0))

namespace Valid

variable {m} {L : Fin 4 → Fin 4 → SignedList temporalFamily} {Λ : ℝ} (V : m.Valid L Λ)
include V

theorem smooth_G (α β : Fin 3) : ChartSmooth m.Ω (m.G α β) :=
  .sum _ fun j _ => (V.smooth_e j α).mul (V.smooth_e j β)

theorem smooth_div (j : Fin 3) : ChartSmooth m.Ω (m.div j) :=
  .sum _ fun k _ => V.smooth_A k.succ k.succ j.succ

theorem smooth_drift (β : Fin 3) : ChartSmooth m.Ω (m.drift β) :=
  .sum _ fun j _ => ((V.smooth_div j).mul (V.smooth_e j β)).add
    (.sum _ fun α _ => (V.smooth_e j α).mul (Slab.der_smooth (V.smooth_e j β)))

theorem smooth_along (i : Fin 3) {f : Event → ℝ} (hf : ChartSmooth m.Ω f) :
    ChartSmooth m.Ω (m.along i f) :=
  .sum _ fun α _ => (V.smooth_e i α).mul (Slab.der_smooth hf)

theorem smooth_inverse : ChartSmooth m.Ω fun z => (m.n z)⁻¹ :=
  V.smooth_n.inv fun z hz => (V.lapse_pos z hz).ne'

theorem smooth_normal {f : Event → ℝ} (hf : ChartSmooth m.Ω f) : ChartSmooth m.Ω (m.normal f) :=
  V.smooth_inverse.mul (Slab.der_smooth hf)

/-- Two frame derivatives in coordinates. -/
theorem along_along (i j : Fin 3) {f : Event → ℝ} (hf : ChartSmooth m.Ω f) :
    EqOn (m.along i (m.along j f)) (fun z => ∑ α, ∑ β,
      (m.e i α z * m.e j β z * m.dx α (m.dx β f) z +
        m.e i α z * m.dx α (m.e j β) z * m.dx β f z)) m.Ω := by
  intro z hz
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [show m.dx α (m.along j f) z = ∑ β, (m.dx α (m.e j β) z * m.dx β f z +
    m.e j β z * m.dx α (m.dx β f) z) from (Slab.der_sum _ (fun β _ =>
      (V.smooth_e j β).mul (Slab.der_smooth hf)) hz).trans (Finset.sum_congr rfl fun β _ =>
        Slab.der_mul (V.smooth_e j β) (Slab.der_smooth hf) hz),Finset.mul_sum]
  exact Finset.sum_congr rfl fun β _ => by ring

/-- The frame formula of the leaf Laplacian is the operator with coefficients `G` and `drift`. -/
theorem op_frame {f : Event → ℝ} (hf : ChartSmooth m.Ω f) :
    EqOn (fun z => ∑ i, m.along i (m.along i f) z + ∑ l, m.div l z * m.along l f z)
      (m.op m.G m.drift f) m.Ω := by
  intro z hz
  have h₁ : ∑ i, m.along i (m.along i f) z = ∑ α, ∑ β, m.G α β z * m.dx α (m.dx β f) z +
      ∑ β, (∑ j, ∑ α, m.e j α z * m.dx α (m.e j β) z) * m.dx β f z := by
    simp only [V.along_along _ _ hf hz,Finset.sum_add_distrib,G,Finset.sum_mul]
    congr 1
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun α _ => Finset.sum_comm
    · have h (j : Fin 3) := Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun α β => m.e j α z * m.dx α (m.e j β) z * m.dx β f z)
      simp only [h]
      exact Finset.sum_comm
  have h₂ : ∑ l, m.div l z * m.along l f z = ∑ β, (∑ j, m.div j z * m.e j β z) * m.dx β f z := by
    simp only [along,Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun j _ => by ring
  change _ + _ = _
  rw [h₁,h₂,Slab.op,add_assoc,← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [drift,Finset.sum_add_distrib]
  ring

/-- The scalar equation of an entry of `A₀`. -/
theorem equation (α β : Fin 4) :
    EqOn (m.op m.G m.drift (m.A 0 α β)) (fun z => sign α * m.signed (L α β) z) m.Ω :=
  fun z hz => (V.op_frame (V.smooth_A 0 α β) hz).symm.trans (V.source α β z hz)

/-- The scalar equation of the time derivative of an entry of `A₀`. -/
theorem equation_dot (α β : Fin 4) :
    EqOn (m.op m.G m.drift (m.dt (m.A 0 α β))) (fun z =>
      m.dt (fun y => sign α * m.signed (L α β) y) z -
        m.op (fun γ η => m.dt (m.G γ η)) (fun η => m.dt (m.drift η)) (m.A 0 α β) z) m.Ω := by
  intro z hz
  have h := (Slab.der_congr (V.equation α β) hz).symm.trans
    (Slab.op_dot V.smooth_G V.smooth_drift (V.smooth_A 0 α β) hz)
  exact eq_sub_of_add_eq h.symm

/-- The time derivative of the inverse metric contains only spatial connection entries. -/
theorem inverse_dot (α β : Fin 3) : EqOn (m.dt (m.G α β)) (fun z => ∑ j, ∑ k,
    m.n z * (m.A j.succ 0 k.succ z + m.A k.succ 0 j.succ z) * (m.e k α z * m.e j β z)) m.Ω := by
  intro z hz
  have h : m.dt (m.G α β) z = ∑ j, (m.dt (m.e j α) z * m.e j β z +
      m.e j α z * m.dt (m.e j β) z) :=
    (Slab.der_sum _ (fun j _ => (V.smooth_e j α).mul (V.smooth_e j β)) hz).trans
      (Finset.sum_congr rfl fun j _ => Slab.der_mul (V.smooth_e j α) (V.smooth_e j β) hz)
  rw [h]
  simp only [V.frame_dot _ _ z hz,Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm (f := fun j k => m.e j α z * (m.n z *
    (m.A 0 k.succ j.succ z + m.A j.succ 0 k.succ z) * m.e k β z)),← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [V.skew j.succ k.succ z hz]
  ring

/-- The operator has divergence form with the volume density. -/
theorem flux : Flux m.toSlab (Λ ^ (-5/2 : ℝ)) (Λ ^ (5/2 : ℝ)) (Λ ^ (3/2 : ℝ)) m.ρ m.G m.drift where
  pos := Real.rpow_pos_of_pos (zero_lt_one.trans_le V.ratio) _
  smooth_ρ := V.smooth_ρ
  smooth_G := V.smooth_G
  density := V.density
  lower := V.lower
  upper := V.upper
  divergence β z hz := by
    have s (j α : Fin 3) : ChartSmooth m.Ω fun y => m.ρ y * m.e j α y :=
      V.smooth_ρ.mul (V.smooth_e j α)
    have h (α : Fin 3) : m.dx α (fun y => m.ρ y * m.G α β y) z =
        ∑ j, (m.dx α (fun y => m.ρ y * m.e j α y) z * m.e j β z +
          m.ρ z * m.e j α z * m.dx α (m.e j β) z) := by
      have he : EqOn (fun y => m.ρ y * m.G α β y)
          (fun y => ∑ j, m.ρ y * m.e j α y * m.e j β y) m.Ω := fun y _ => by
        simp only [G,Finset.mul_sum,mul_assoc]
      exact (Slab.der_congr he hz).trans ((Slab.der_sum _ (fun j _ => (s j α).mul
        (V.smooth_e j β)) hz).trans (Finset.sum_congr rfl fun j _ =>
          Slab.der_mul (s j α) (V.smooth_e j β) hz))
    simp only [h]
    rw [Finset.sum_comm,drift,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_add_distrib,← Finset.sum_mul,V.divergence j z hz,mul_add,Finset.mul_sum,
      mul_assoc]
    exact congrArg _ (Finset.sum_congr rfl fun α _ => mul_assoc _ _ _)

end Valid

end Model

end Curvature.Connection.Temporal.Continuity
