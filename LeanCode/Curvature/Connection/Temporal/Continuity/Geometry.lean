import Curvature.Connection.Entries.Acceleration
import Curvature.Connection.Temporal.Continuity.Model
import Curvature.Connection.Temporal.Continuity.Statement
import Curvature.Elliptic.LocalBackground

/-!
# The scalar model of a normal product

For `st:connection:temporal-norms:continuity`. The coordinate fields of a normal product form a
valid model. The identities are those of the product chart, the source is the list of
`st:connection:A0`(c), and the ellipticity bounds are those of `st:fd007-1:metric-matrix`. The
inverse metric tends to the identity at infinity on every leaf, by `G - I = G (I - g)`.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal NNReal ContDiff Manifold Topology RealInnerProductSpace Matrix
noncomputable section

namespace Curvature.Connection.Temporal.Continuity

open Harmonic (X)
open Bel (ChartSmooth)
open Optical.NormalData (Event)
open Sobolev (axis)
open FrameAlgebra (temporalFamily)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} {a b : ℝ}

/-- The coordinate fields of a normal product. -/
def _root_.Curvature.Connection.Temporal.NormalProduct.model (N : NormalProduct C a b) : Model where
  a := a
  b := b
  Ω := N.Ω
  le := N.le
  mem _ hs x := N.mem hs x
  unique := N.chart.unique
  closure := N.closure_interior
  n := N.chart.n
  ρ := N.chart.ρ
  g α β z := N.chart.gram z α β
  e i α z := N.chart.frame i z α
  A := N.chart.entry
  acc i z := fderivWithin ℝ (fun y => Real.log (N.chart.n y)) N.Ω z ((0:ℝ),N.chart.frame i z)

variable (N : NormalProduct C a b)

theorem model_metric {z : Event} (hz : z ∈ N.Ω) (α β : Fin 3) :
    N.model.G α β z = N.chart.inv z α β := by
  rw [← N.chart.columns_inverse hz,Matrix.mul_apply]
  rfl

/-- The derivative along a frame field. -/
theorem model_along (i : Fin 3) (f : Event → ℝ) :
    N.model.along i f = fun z => fderivWithin ℝ f N.Ω z ((0:ℝ),N.chart.frame i z) :=
  funext fun z => (Slab.der_combine (S := N.model.toSlab) (f := f) (N.chart.frame i z) z).symm

theorem frame_component (i α : Fin 3) : ChartSmooth N.Ω fun z => N.chart.frame i z α :=
  (N.chart.smooth_frame i).map (EuclideanSpace.proj α : X →L[ℝ] ℝ).contDiff

theorem log_smooth : ChartSmooth N.Ω fun z => Real.log (N.chart.n z) :=
  N.chart.smooth_n.mapOn isOpen_compl_singleton Real.contDiffOn_log
    fun _ hz => (N.chart.n_pos hz).ne'

theorem model_acc (i : Fin 3) (p : M) : N.model.acc i (N.chart.map p) = C.a i p := by
  rw [C.acceleration_log,show (fun q => Real.log (lapse I g t q)) =
    (fun z => Real.log (N.chart.n z)) ∘ N.chart.map from funext fun q => by
      rw [Function.comp_apply,N.chart.lapse_eq q]]
  exact (N.chart.d_eq (log_smooth N) p i).symm

/-- The mixed entries of the model. -/
theorem model_mixed (μ α β : Fin 4) :
    (fun q => C.A μ q α β) = N.model.U μ α β ∘ N.chart.map := funext fun q => by
  change _ = sign α * N.chart.entry μ α β (N.chart.map q)
  rw [← N.chart.entry_eq,lower,Matrix.of_apply,← mul_assoc,sign_mul,one_mul]

theorem mixed_smooth (μ α β : Fin 4) : ChartSmooth N.Ω (N.model.U μ α β) :=
  (ChartSmooth.const _).mul (N.chart.entry_smooth μ α β)

theorem model_d (i : Fin 3) {f : Event → ℝ} (hf : ChartSmooth N.Ω f) (p : M) :
    C.d (f ∘ N.chart.map) p i = N.model.along i f (N.chart.map p) := by
  rw [N.chart.d_eq hf,model_along]

/-! ### The source -/

theorem model_generator (b : temporalFamily.Index) (p : M) :
    C.value temporalFamily b p = N.model.generator b (N.chart.map p) := by
  have h₁ (b : FrameAlgebra.pot.Index) :
      C.value FrameAlgebra.pot b p = N.model.pot b (N.chart.map p) := by
    cases b with
    | inl b => exact congrFun (model_mixed N b.1.succ b.2.1 b.2.2) p
    | inr i => exact (C.ev_a p i).trans (model_acc N i p).symm
  have h₂ (b : FrameAlgebra.der.Index) :
      C.value FrameAlgebra.der b p = N.model.der₁ b (N.chart.map p) := by
    rcases b with (b | b) | b
    · change C.d (fun q => C.A b.2.1.succ q b.2.2.1 b.2.2.2) p b.1 = _
      rw [model_mixed N]
      exact model_d N b.1 (mixed_smooth N _ _ _) p
    · change C.T (fun q => C.A b.1.succ q b.2.1 b.2.2) p = _
      rw [model_mixed N]
      exact N.chart.T_eq (mixed_smooth N _ _ _) p
    · change C.d (fun q => C.A 0 q b.2.1 b.2.2) p b.1 = _
      rw [model_mixed N]
      exact model_d N b.1 (mixed_smooth N _ _ _) p
  have h₃ (b : Family.conn.Index) :
      C.value Family.conn b p = N.model.connection b (N.chart.map p) := by
    cases b with
    | inl b => exact congrFun (model_mixed N b.1.succ b.2.1 b.2.2) p
    | inr b => exact congrFun (model_mixed N 0 b.1 b.2) p
  rcases b with b | b
  · exact congrArg₂ (· * ·) (h₁ b.1) (h₂ b.2)
  · exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (h₁ b.1.1) (h₁ b.1.2)) (h₃ b.2)

theorem model_signed (L : SignedList temporalFamily) (p : M) :
    C.signed L p = N.model.signed L (N.chart.map p) :=
  congrArg List.sum (List.map_congr_left fun x _ => by rw [model_generator N])

/-- The frame formula of the leaf Laplacian, at every point of the product. -/
theorem lap_frame {f : Event → ℝ} (hf : ChartSmooth N.Ω f) (p : M) :
    C.lap (f ∘ N.chart.map) p = ∑ i, N.model.along i (N.model.along i f) (N.chart.map p) +
      ∑ l, N.model.div l (N.chart.map p) * N.model.along l f (N.chart.map p) := by
  have hs (i : Fin 3) : ChartSmooth N.Ω (N.model.along i f) := by
    rw [model_along]
    exact hf.along N.chart.unique ((ChartSmooth.const _).pair (N.chart.smooth_frame i))
  have h₁ (i : Fin 3) : (fun q => C.d (f ∘ N.chart.map) q i) = N.model.along i f ∘ N.chart.map :=
    funext fun q => model_d N i hf q
  rw [C.lap_eq_div,Setting.divSpace,sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [h₁ i]
    exact model_d N i (hs i) p
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [show C.d (f ∘ N.chart.map) p l = N.model.along l f (N.chart.map p) from congrFun (h₁ l) p,
      ← neg_mul]
    refine congrArg (· * _) ((Finset.sum_neg_distrib _).symm.trans
      (Finset.sum_congr rfl fun i _ => ?_))
    have h := C.lower_A (p := p) i.succ i.succ l.succ
    change _ = N.chart.entry i.succ i.succ l.succ (N.chart.map p)
    rw [← N.chart.entry_eq,h]
    simp [Setting.r,Setting.spatialA,rot,lower]

/-- The scalar equation of the entries of `A₀`. -/
theorem model_source {L : Fin 4 → Fin 4 → SignedList temporalFamily}
    (hL : ∀ α β p, C.lap (fun q => C.A 0 q α β) p = C.signed (L α β) p) (α β : Fin 4) (p : M) :
    ∑ i, N.model.along i (N.model.along i (N.model.A 0 α β)) (N.chart.map p) +
      ∑ l, N.model.div l (N.chart.map p) * N.model.along l (N.model.A 0 α β) (N.chart.map p) =
        sign α * N.model.signed (L α β) (N.chart.map p) := by
  have hf := N.chart.entry_smooth 0 α β
  have h₀ := hL α β p
  rw [model_signed N,model_mixed N 0 α β,lap_frame N (mixed_smooth N 0 α β)] at h₀
  have hs (i : Fin 3) : ChartSmooth N.Ω (N.model.along i (N.model.A 0 α β)) := by
    rw [model_along]
    exact hf.along N.chart.unique ((ChartSmooth.const _).pair (N.chart.smooth_frame i))
  have hc (i : Fin 3) {f h : Event → ℝ} (hf : ChartSmooth N.Ω f)
      (he : EqOn h (fun z => sign α * f z) N.Ω) :
      EqOn (N.model.along i h) (fun z => sign α * N.model.along i f z) N.Ω := by
    intro z hz
    change ∑ γ, _ = sign α * ∑ γ, _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    have h₁ := (Slab.der_congr (S := N.model.toSlab) (v := ((0:ℝ),(axis γ : X))) he hz).trans
      (Slab.der_const_mul (S := N.model.toSlab) (sign α) hf hz)
    exact (congrArg (N.model.e i γ z * ·) h₁).trans (mul_left_comm _ _ _)
  have e₁ (i : Fin 3) := hc i hf (h := N.model.U 0 α β) fun _ _ => rfl
  have e₂ (i : Fin 3) := hc i (hs i) (e₁ i)
  have hm := N.chart.mem p
  simp only [e₁ _ hm,e₂ _ hm] at h₀
  rw [← h₀,mul_add,Finset.mul_sum,Finset.mul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) (Finset.sum_congr rfl fun l _ => ?_)
  · rw [← mul_assoc,sign_mul,one_mul]
  · rw [mul_left_comm (N.model.div l _),← mul_assoc,sign_mul,one_mul]
    rfl

end Curvature.Connection.Temporal.Continuity
