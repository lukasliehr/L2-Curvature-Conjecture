import Curvature.Connection.Temporal.FrameDerivatives
import Curvature.Connection.Temporal.PotentialEnergy
import Curvature.Connection.Temporal.PotentialSizes
import Curvature.Elliptic.ReferenceChart.Entries

/-!
# The curl potential on one leaf of a normal product

For `st:fd038-2:potential-array`. The weak equation of an entry on all leaves is put in divergence
form with a source of order zero in the connection. It is then differentiated in time and tested on
the given leaf. All sizes on this leaf follow from the two energies.
-/

open Filter MeasureTheory Set Manifold IsManifold Matrix
open scoped ENNReal ContDiff Manifold Topology RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Connection

open Harmonic (X)
open Bel (ChartSmooth)
open Optical.NormalData (Event)
open Sobolev (axis classicalGradient S₃ S₃_pos)
open Elliptic.ScalarChart (densityBound densityBound_pos)
open Elliptic.ReferenceChart (Pair Entries lowered)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}

namespace Setting

variable (C : Setting I g t) {ι : Type*}

/-- The array of the derivatives `T F_i`. -/
def timeArray (F : M → EuclideanSpace ℝ ι) (p : M) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i => C.T (fun q => F q i) p

/-- The array of the frame derivatives `e_j F_i`. -/
def derivArray (F : M → EuclideanSpace ℝ ι) (p : M) : EuclideanSpace ℝ (Fin 3 × ι) :=
  WithLp.toLp 2 fun k => C.d (fun q => F q k.2) p k.1

/-- The independent lowered entries of `A = (A₁,A₂,A₃)`. -/
def spatialEntries (p : M) : Entries (Fin 3) := lowered fun l : Fin 3 => C.A l.succ p

/-- The independent lowered entries of `A₀`. -/
def temporalEntries (p : M) : Entries Unit := lowered fun _ : Unit => C.A 0 p

end Setting

namespace Temporal

namespace ProductChart

variable {C : Setting I g t} {Ω : Set Event} (P : ProductChart C Ω)

theorem entry_skew {z : Event} (hz : z ∈ Ω) (μ α β : Fin 4) :
    P.entry μ α β z = -P.entry μ β α z := by
  obtain ⟨p,rfl⟩ := P.exists_point hz
  rw [← P.entry_eq,← P.entry_eq]
  exact C.skew p _ α β

theorem entry_dot_skew {z : Event} (hz : z ∈ Ω) (μ α β : Fin 4) :
    dot Ω (P.entry μ α β) z = -dot Ω (P.entry μ β α) z := by
  have h := ((P.entry_smooth μ β α).has hz).fun_neg.congr (fun y hy => P.entry_skew hy μ α β)
    (P.entry_skew hz μ α β)
  exact DFunLike.congr_fun (h.fderivWithin (P.unique z hz)) ((1:ℝ),(0:X))

theorem upper_bound {f : Fin 4 → Fin 4 → ℝ} (hs : ∀ α β, f α β = -f β α) {r : ℝ} (h₀ : 0 ≤ r)
    (h : ∀ ab : Pair, |f ab.val.1 ab.val.2| ≤ r) (α β : Fin 4) : |f α β| ≤ r := by
  rcases lt_trichotomy α β with h' | rfl | h'
  · exact h ⟨(α,β),h'⟩
  · have h₁ := hs α α
    rw [show f α α = 0 by linarith,abs_zero]
    exact h₀
  · rw [hs,abs_neg]
    exact h ⟨(β,α),h'⟩

theorem spatial_entry (l : Fin 3) (ab : Pair) :
    (fun q => C.spatialEntries q (l,ab)) = P.entry l.succ ab.val.1 ab.val.2 ∘ P.map :=
  funext fun q => P.entry_eq l.succ ab.val.1 ab.val.2 q

/-- The array norms bound every entry, not only the independent ones. -/
theorem sizes (p : M) (hl : P.n (P.map p) ≤ 1) : P.Sizes (P.map p) ‖C.spatialEntries p‖
    ‖C.temporalEntries p‖ ‖C.timeArray C.spatialEntries p‖ where
  space l := upper_bound (P.entry_skew (P.mem p) l.succ) (norm_nonneg _) fun ab => by
    rw [← P.entry_eq]
    exact PiLp.norm_apply_le (C.spatialEntries p) (l,ab)
  time := upper_bound (P.entry_skew (P.mem p) 0) (norm_nonneg _) fun ab => by
    rw [← P.entry_eq]
    exact PiLp.norm_apply_le (C.temporalEntries p) ((),ab)
  rate l := upper_bound (P.entry_dot_skew (P.mem p) l.succ) (norm_nonneg _) fun ab => by
    have hn := P.n_pos (P.mem p)
    have h := P.T_eq (P.entry_smooth l.succ ab.val.1 ab.val.2) p
    rw [← P.spatial_entry] at h
    have he : dot Ω (P.entry l.succ ab.val.1 ab.val.2) (P.map p) =
        P.n (P.map p) * C.T (fun q => C.spatialEntries q (l,ab)) p := by
      rw [h,mul_inv_cancel_left₀ hn.ne']
      rfl
    rw [he,abs_mul,abs_of_pos hn]
    exact (mul_le_of_le_one_left (abs_nonneg _) hl).trans
      (PiLp.norm_apply_le (C.timeArray C.spatialEntries p) (l,ab))

section Leaf

variable {s : ℝ} (hs : ∀ x : X, (s,x) ∈ Ω)

theorem slice_eq {x : X} {p : M} (hp : P.map p = (s,x)) : P.slice hs x = p :=
  P.embedding.injective ((P.map_slice hs x).trans hp.symm)

theorem flux_coordinate (x : X) :
    Elliptic.ScalarChart.q (fun y => P.gram (s,y)) x = P.flux (s,x) := rfl

variable {P} in
theorem LeafMetric.form (hg : P.LeafMetric s) (x v : X) :
    Elliptic.ScalarChart.lower * ‖v‖ ^ 2 ≤ ⟪euclideanOperator (P.flux (s,x)) v,v⟫ := by
  have h := ((hg.bounds_q x).2.2.1 v).1
  have he : ⟪euclideanOperator (P.flux (s,x)) v,v⟫ = v.ofLp ⬝ᵥ P.flux (s,x) *ᵥ v.ofLp := by
    rw [euclideanOperator_apply,PiLp.inner_apply,dotProduct]
    exact Finset.sum_congr rfl fun i _ => rfl
  rwa [he]

end Leaf

end ProductChart

namespace NormalProduct

variable {C : Setting I g t} {a b : ℝ} (N : NormalProduct C a b)

/-- The compact test equations `-Δ B_i = ∑ ε_{ijl} e_j A_l` of the normalized curl potential in the
independent lowered entries, on every leaf. -/
def CurlTests (B : Event → Entries (Fin 3)) : Prop :=
  ∀ s : ℝ, ∀ hs : s ∈ Icc a b, ∀ (i : Fin 3) (ab : Pair) (v : X → ℝ), ContDiff ℝ ∞ v →
    HasCompactSupport v →
      ∫ x, ⟪euclideanOperator (Elliptic.ScalarChart.q (fun y => N.chart.gram (s,y)) x)
        (classicalGradient (fun y => B (s,y) (i,ab)) x),classicalGradient v x⟫ =
      ∫ x, Elliptic.ScalarChart.ρ (fun y => N.chart.gram (s,y)) x *
        (∑ m, ∑ l, WeylArray.epsilon i m l *
          C.d (fun q => C.spatialEntries q (l,ab)) (N.chart.slice (N.mem hs) x) m) * v x

variable {N} {B : Event → Entries (Fin 3)} (hB : ChartSmooth N.Ω B)

include hB in
theorem component_smooth (k : Fin 3 × Pair) : ChartSmooth N.Ω fun z => B z k :=
  hB.map (PiLp.proj 2 (fun _ : Fin 3 × Pair => ℝ) k :
    Entries (Fin 3) →L[ℝ] ℝ).contDiff

/-- The vector field in the equation of one entry in divergence form. -/
def fluxField (N : NormalProduct C a b) (B : Event → Entries (Fin 3)) (k : Fin 3 × Pair)
    (z : Event) : X :=
  applyL (N.chart.flux z) (spaceGrad N.Ω (fun z => B z k) z) +
    N.chart.sourceField k.1 k.2.val.1 k.2.val.2 z

include hB in
theorem fluxField_smooth (k : Fin 3 × Pair) : ChartSmooth N.Ω (N.fluxField B k) :=
  ((N.chart.flux_smooth.map applyL.contDiff).eval
    (spaceGrad_smooth (component_smooth hB k) N.chart.unique)).add
      (N.chart.sourceField_smooth _ _ _)

include hB in
/-- The weak equation after integration by parts on one leaf. -/
theorem flux_tests (hT : N.CurlTests B) (k : Fin 3 × Pair) {s : ℝ} (hs : s ∈ Icc a b)
    {v : X → ℝ} (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) :
    ∫ x, ⟪N.fluxField B k (s,x),classicalGradient v x⟫ =
      ∫ x, N.chart.sourceScalar k.1 k.2.val.1 k.2.val.2 (s,x) * v x := by
  obtain ⟨i,ab⟩ := k
  have hm := N.mem hs
  have hu := component_smooth hB (i,ab)
  let V (jl : Fin 3 × Fin 3) (x : X) : ℝ :=
    WeylArray.epsilon i jl.1 jl.2 * N.chart.entry jl.2.succ ab.val.1 ab.val.2 (s,x)
  let W (jl : Fin 3 × Fin 3) (x : X) : X := N.chart.ρ (s,x) • N.chart.frame jl.1 (s,x)
  have hV (jl : Fin 3 × Fin 3) : ContDiff ℝ ∞ (V jl) :=
    contDiff_const.mul (leaf_smooth (N.chart.entry_smooth _ _ _) hm)
  have hW (jl : Fin 3 × Fin 3) : ContDiff ℝ ∞ (W jl) :=
    (leaf_smooth N.chart.ρ_smooth hm).smul (leaf_smooth (N.chart.smooth_frame jl.1) hm)
  have hY : Continuous fun x : X => applyL (N.chart.flux (s,x))
      (spaceGrad N.Ω (fun z => B z (i,ab)) (s,x)) :=
    (leaf_smooth ((N.chart.flux_smooth.map applyL.contDiff).eval
      (spaceGrad_smooth hu N.chart.unique)) hm).continuous
  have hd (jl : Fin 3 × Fin 3) (x : X) : fderiv ℝ (V jl) x (W jl x) =
      N.chart.ρ (s,x) * (WeylArray.epsilon i jl.1 jl.2 *
        C.d (fun q => C.spatialEntries q (jl.2,ab)) (N.chart.slice hm x) jl.1) := by
    have h₁ : fderiv ℝ (V jl) x (W jl x) = WeylArray.epsilon i jl.1 jl.2 *
        fderivWithin ℝ (N.chart.entry jl.2.succ ab.val.1 ab.val.2) N.Ω (s,x)
          ((0:ℝ),N.chart.ρ (s,x) • N.chart.frame jl.1 (s,x)) := by
      rw [← space_eq (N.chart.entry_smooth _ _ _) hm]
      have hD := ((leaf_smooth (N.chart.entry_smooth jl.2.succ ab.val.1 ab.val.2)
        hm).differentiable (by simp) x).hasFDerivAt.const_mul (WeylArray.epsilon i jl.1 jl.2)
      exact DFunLike.congr_fun hD.fderiv _
    have h₂ : ((0:ℝ),N.chart.ρ (s,x) • N.chart.frame jl.1 (s,x)) =
        N.chart.ρ (s,x) • ((0:ℝ),N.chart.frame jl.1 (s,x)) :=
      Prod.ext (mul_zero _).symm rfl
    rw [h₁,h₂,map_smul,N.chart.spatial_entry,N.chart.d_eq (N.chart.entry_smooth _ _ _),
      N.chart.map_slice,smul_eq_mul]
    ring
  have h := LeafEquation.flux_form hY hV hW hv hc (by
    refine Eq.trans ?_ ((hT s hs i ab v hv hc).trans ?_)
    · refine integral_congr_ae (.of_forall fun x => ?_)
      change _ = ⟪euclideanOperator (N.chart.flux (s,x)) _,_⟫
      rw [spaceGrad_leaf hu hm]
      rfl
    · refine integral_congr_ae (.of_forall fun x => ?_)
      change N.chart.ρ (s,x) * _ * v x = _
      simp only [hd]
      rw [← Finset.mul_sum,Fintype.sum_prod_type])
  refine Eq.trans ?_ (h.trans ?_)
  · rfl
  · refine integral_congr_ae (.of_forall fun x => ?_)
    change -(∑ jl, V jl x * LeafEquation.flatDiv (W jl) x) * v x = _
    congr 2
    refine Finset.sum_congr rfl fun jl _ => congrArg _ ?_
    refine Eq.trans ?_ (N.chart.div_frame (hm x) jl.1)
    exact Finset.sum_congr rfl fun a _ => congrArg (fun w : X => w a)
      (space_eq (N.chart.ρ_smooth.smul (N.chart.smooth_frame jl.1)) hm x (axis a))

/-- The additional vector field in the differentiated equation. -/
def rateField (N : NormalProduct C a b) (B : Event → Entries (Fin 3)) (k : Fin 3 × Pair)
    (z : Event) : X :=
  applyL (dot N.Ω N.chart.flux z) (spaceGrad N.Ω (fun z => B z k) z) +
    dot N.Ω (N.chart.sourceField k.1 k.2.val.1 k.2.val.2) z

include hB in
theorem fluxField_dot (k : Fin 3 × Pair) {z : Event} (hz : z ∈ N.Ω) :
    dot N.Ω (N.fluxField B k) z =
      applyL (N.chart.flux z) (spaceGrad N.Ω (dot N.Ω fun z => B z k) z) + N.rateField B k z := by
  have hu := component_smooth hB k
  have h₁ := (applyL.hasFDerivAt.comp_hasFDerivWithinAt z (N.chart.flux_smooth.has hz)).clm_apply
    ((spaceGrad_smooth hu N.chart.unique).has hz)
  have h₂ := h₁.fun_add ((N.chart.sourceField_smooth k.1 k.2.val.1 k.2.val.2).has hz)
  have h := DFunLike.congr_fun (h₂.fderivWithin (N.chart.unique z hz)) ((1:ℝ),(0:X))
  refine h.trans ?_
  have hg := spaceGrad_dot hu N.chart.unique hz (N.closure_interior hz)
  rw [rateField,← hg,← add_assoc]
  rfl

include hB in
/-- The time derivative of the weak equation. -/
theorem rate_tests (hab : a < b) (hT : N.CurlTests B) (k : Fin 3 × Pair) {s : ℝ}
    (hs : s ∈ Icc a b) {v : X → ℝ} (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) :
    ∫ x, ⟪applyL (N.chart.flux (s,x)) (spaceGrad N.Ω (dot N.Ω fun z => B z k) (s,x)) +
        N.rateField B k (s,x),classicalGradient v x⟫ =
      ∫ x, dot N.Ω (N.chart.sourceScalar k.1 k.2.val.1 k.2.val.2) (s,x) * v x := by
  have h := LeafEquation.differentiate (fluxField_smooth hB k) (N.chart.sourceScalar_smooth _ _ _)
    N.chart.unique hab (fun r hr x => N.mem hr x)
    (fun r hr v hv hc => flux_tests hB hT k hr hv hc) hs hv hc
  simpa only [fluxField_dot hB k (N.mem hs _)] using h

end NormalProduct

end Temporal

end Curvature.Connection
