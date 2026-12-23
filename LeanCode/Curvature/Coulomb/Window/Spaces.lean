import Curvature.Coulomb.Window.LeafContinuity

/-!
# Coordinate spaces on a normal window

Lemma `st:fd043-1:window-spaces`. The metrics of a window are uniformly comparable with the
Euclidean metric and their Christoffel symbols are uniformly bounded. Every leaf is therefore a
coordinate leaf with the same constants. The intrinsic spaces `X_{g(t)}(V)` and
`H¹_ext(g(t);V)` are the coordinate spaces, with equivalent norms whose constants do not depend
on the leaf, and the norm of `X_{g(t)}` is continuous in the leaf and the class.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold BoundedContinuousFunction
open scoped Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb

open CoordinateDensity (matrix density)
open Harmonic (X volumeMeasure)
open MetricWeights (Comparable)
open Elliptic (H1 Form L2Field)
open Window (EquivalentNorm BoundedPath)

local notation "I" => 𝓘(ℝ, X)

/-- The values of a path of bounded fields at one point are continuous in time. -/
theorem _root_.Curvature.Coulomb.Window.BoundedPath.value_continuous {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] {a b : ℝ} {k : ℕ∞} {r : ℕ} {f : ℝ → X → W}
    (h : BoundedPath a b k r f) (x : X) : Continuous fun t : Icc a b => f t x := by
  obtain ⟨F, hF, he⟩ := h
  have hv : Continuous fun t : Icc a b => F t := by
    by_cases hab : a = b
    · subst hab
      haveI : Subsingleton (Icc a a) :=
        ⟨fun s t => Subtype.ext ((le_antisymm s.2.2 s.2.1).trans (le_antisymm t.2.2 t.2.1).symm)⟩
      exact continuous_of_const fun s t => congrArg (fun t : Icc a a => F t) (Subsingleton.elim s t)
    · rw [Connection.Buffer.Path, if_neg hab] at hF
      exact continuousOn_iff_continuous_restrict.mp hF.continuousOn
  have hr : Continuous fun t : Icc a b =>
      Connection.Buffer.Cb.read (Connection.Buffer.zero r) (F t) x :=
    (continuous_eval_const x).comp
      ((Connection.Buffer.Cb.read (Connection.Buffer.zero r)).continuous.comp hv)
  exact hr.congr fun t => congrFun (he t t.2) x

namespace CoordinateLeaf

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem array_mem_leaf (S : CoordinateLeaf) {i : ℕ} {U : Field X V i} (hU : Mem S.riem 2 U) :
    MemLp (slotArray U) 2 (volumeMeasure S.riem) :=
  (S.array_of_mem one_le_two hU).of_measure_le_smul ENNReal.ofReal_ne_top
    (volume_comparison S.riem S.one_le S.comparable).1

/-- Membership in `X_g(V)` depends only on the classes of the value and the derivatives. -/
theorem isX_congr (S : CoordinateLeaf) {v v' : X → V} {w w' : Field X V 1} {h h' : Field X V 2}
    (hx : IsX S.riem v w h) (hv : v =ᵐ[volume] v') (hw : ∀ᵐ x, w x = w' x)
    (hh : ∀ᵐ x, h x = h' x) : IsX S.riem v' w' h' := by
  have hv' := (ae_density S.riem).mpr hv
  have hw' := (ae_density S.riem).mpr hw
  have hh' := (ae_density S.riem).mpr hh
  have m₀ : MemLp v' 6 (volumeMeasure S.riem) := hx.value.ae_eq hv'
  have m₁ := hx.differential.congr hw'
  have m₂ := hx.hessian.congr hh'
  have hf : ∀ᵐ x ∂volumeMeasure S.riem, function v x = function v' x :=
    hv'.mono fun x hx => congrArg (fun y : V => function (fun _ : X => y) x) hx
  have w₁ := hx.weak.congr S.riem hf hw'
  have w₂ := hx.weak_second.congr S.riem hw' hh'
  refine ⟨⟨m₀, S.localSobolev_two (p := 6) (by norm_num) ?_ (S.array_mem_leaf m₁)
    (S.array_mem_leaf m₂) w₁ w₂, m₁, m₂, w₁, w₂⟩, ?_⟩
  · rw [slotArray_function]
    exact (slotsZero V).toContinuousLinearMap.comp_memLp' m₀
  · obtain ⟨φ, hφ⟩ := hx.approx
    refine ⟨φ, hφ.congr fun n => ?_⟩
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (eLpNorm_congr_ae ?_) (eLpNorm_congr_ae ?_))
      (eLpNorm_congr_ae ?_)
    · filter_upwards [hv'] with x hx
      rw [Pi.sub_apply, Pi.sub_apply, hx]
    · filter_upwards [hw'] with x hx
      have he : (w - differential (φ n).val) x = (w' - differential (φ n).val) x :=
        congrArg (· - differential (φ n).val x) hx
      rw [length_eq_sqrt, length_eq_sqrt, pair, pair, Sequence.Bundle.pair, Sequence.Bundle.pair,
        he]
    · filter_upwards [hh'] with x hx
      have he : (h - cov S.riem.toSmoothMetric (differential (φ n).val)) x =
          (h' - cov S.riem.toSmoothMetric (differential (φ n).val)) x :=
        congrArg (· - cov S.riem.toSmoothMetric (differential (φ n).val) x) hx
      rw [length_eq_sqrt, length_eq_sqrt, pair, pair, Sequence.Bundle.pair, Sequence.Bundle.pair,
        he]

/-- The classes of `X_g(V)` are the classes of the coordinate space `X(V)`. -/
theorem isX_iff (S : CoordinateLeaf) (v : X → V) : (∃ w h, IsX S.riem v w h) ↔
    ∃ u : Elliptic.X ℝ V, v =ᵐ[volume] u.value := by
  constructor
  · rintro ⟨w, h, hx⟩
    obtain ⟨u, hu, -⟩ := S.exists_function hx.toIsY
    exact ⟨u, hu⟩
  · rintro ⟨u, hu⟩
    exact ⟨_, _, S.isX_congr (S.isX u) hu.symm (.of_forall fun _ => rfl) (.of_forall fun _ => rfl)⟩

/-- The derivatives of a class of `X_g(V)` in the coordinates. -/
theorem isX_fields (S : CoordinateLeaf) {v : X → V} {w : Field X V 1} {h : Field X V 2}
    (hx : IsX S.riem v w h) {u : Elliptic.X ℝ V} (hu : v =ᵐ[volume] u.value) :
    (∀ᵐ x, w x = fieldOne u.gradient x) ∧
      (∀ᵐ x, h x = fieldTwo (S.covL V (dX V u)) x) ∧
        Coulomb.normX S.riem w h = (S.normX V).size u := by
  obtain ⟨u', hu', h₁, h₂⟩ := S.exists_function hx.toIsY
  have he : u' = u := Elliptic.X.ext (Lp.ext (hu'.symm.trans hu))
  rw [he] at h₁ h₂
  exact ⟨h₁, h₂, S.normX_eq h₁ h₂⟩

/-- The classes of `H¹_ext(g;V)` are the classes with components in `H¹(ℝ³)`. -/
theorem isH1_iff (S : CoordinateLeaf) (F : Field X V 1) : (∃ G, IsH1 S.riem F G) ↔
    ∃ u : H1 ℝ (Form V), ∀ᵐ x, F x = fieldOne u.value x := by
  constructor
  · rintro ⟨G, h⟩
    obtain ⟨u, hu, -⟩ := S.exists_form h
    exact ⟨u, hu⟩
  · rintro ⟨u, hu⟩
    have h := S.isH1 u
    have hu' := (ae_density S.riem).mpr (hu.mono fun _ hx => hx.symm)
    exact ⟨_, h.value.congr hu', h.derivative,
      h.weak.congr S.riem hu' (.of_forall fun _ => rfl)⟩

/-- The covariant derivative of a class of `H¹_ext(g;V)` in the coordinates. -/
theorem isH1_fields (S : CoordinateLeaf) {F : Field X V 1} {G : Field X V 2}
    (h : IsH1 S.riem F G) {u : H1 ℝ (Form V)} (hu : ∀ᵐ x, F x = fieldOne u.value x) :
    (∀ᵐ x, G x = fieldTwo (S.covL V u) x) ∧ normH1 S.riem F G = (S.normH V).size u := by
  obtain ⟨u', h₁, h₂⟩ := S.exists_form h
  have he : u' = u := form_unique (by
    filter_upwards [h₁, hu] with x hx hx'
    rw [← hx, hx'])
  rw [he] at h₁ h₂
  exact ⟨h₂, S.normH_eq h₁ h₂⟩

end CoordinateLeaf

namespace WindowData

variable {a b C_S K C_A : ℝ}

/-- One comparison constant and one bound for the Christoffel symbols serve all leaves. -/
theorem leaf_bounds (D : WindowData a b C_S K C_A) : ∃ Λ B : ℝ, 1 ≤ Λ ∧ ∀ t ∈ Icc a b,
    Comparable (D.metric t) Λ ∧ ∀ c i j y, |symbol (D.metric t) c i j y| ≤ B := by
  obtain ⟨Λ, hΛ, hc⟩ := D.comparable
  rcases lt_or_ge b a with hab | hab
  · exact ⟨Λ, 0, hΛ, fun t ht => absurd (ht.1.trans ht.2) (not_le.mpr hab)⟩
  choose C hC hb using fun p : Fin 3 × Fin 3 × Fin 3 =>
    (D.symbol_path 0 p.1 p.2.1 p.2.2).uniform hab
  refine ⟨Λ, ∑ p, C p, hΛ, fun t ht => ⟨hc t ht, fun c i j y => ?_⟩⟩
  have h := hb (c, i, j) (Connection.Buffer.zero 0) t ht y
  rw [show Mixed.derivs Sobolev.axis (Connection.Buffer.zero 0).val
    (symbol (D.metric t) c i j) = symbol (D.metric t) c i j from
      Mixed.derivs_zero _ _] at h
  exact h.trans (Finset.single_le_sum (fun p _ => hC p) (Finset.mem_univ (c, i, j)))

/-- The comparison constant of a window. -/
def ratio (D : WindowData a b C_S K C_A) : ℝ := D.leaf_bounds.choose

/-- The bound for the Christoffel symbols of a window. -/
def symbolBound (D : WindowData a b C_S K C_A) : ℝ := D.leaf_bounds.choose_spec.choose

/-- A leaf of a window with the constants of the window. -/
def leaf (D : WindowData a b C_S K C_A) {t : ℝ} (ht : t ∈ Icc a b) : CoordinateLeaf where
  g := D.metric t
  riem := D.riemannian ht
  ratio := D.ratio
  one_le := D.leaf_bounds.choose_spec.choose_spec.1
  comparable := (D.leaf_bounds.choose_spec.choose_spec.2 t ht).1
  bound := D.symbolBound
  symbols := (D.leaf_bounds.choose_spec.choose_spec.2 t ht).2

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The constant of the norm equivalences of a window. -/
theorem const_eq (D : WindowData a b C_S K C_A) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ (t : ℝ) (ht : t ∈ Icc a b), ((D.leaf ht).normH V).const = C₀ := by
  rcases lt_or_ge b a with hab | hab
  · exact ⟨1, le_rfl, fun t ht => absurd (ht.1.trans ht.2) (not_le.mpr hab)⟩
  · exact ⟨_, ((D.leaf (left_mem_Icc.mpr hab)).normH V).one_le, fun _ _ => rfl⟩

/-- The norm of `H¹_ext(g(t);V)` is continuous in the leaf and the class. -/
theorem normH_continuous (D : WindowData a b C_S K C_A) :
    Continuous fun p : Icc a b × H1 ℝ (Form V) => ((D.leaf p.1.2).normH V).size p.2 := by
  refine continuous_prod_of_continuous_lipschitzWith' _
    (Real.toNNReal ((1 + 27 * D.symbolBound) * (√D.ratio ^ 2 * D.ratio ^ (3/2:ℝ))))
      (fun t => LipschitzWith.of_dist_le' fun F G => ?_) fun F => ?_
  · rw [Real.dist_eq, dist_eq_norm]
    exact (((D.leaf t.2).normH V).abs_sub_le F G).trans (((D.leaf t.2).normH V).upper _)
  · refine CoordinateLeaf.normH_continuous (fun t : Icc a b => D.leaf t.2) (fun _ => rfl)
      (fun _ => rfl) (fun x => ?_) (fun c i j x => ?_) F
    · exact (D.bounded_metric 0).value_continuous x
    · exact (D.symbol_path 0 c i j).value_continuous x

/-- The norm of `X_{g(t)}(V)` is continuous in the leaf and the class. -/
theorem normX_continuous (D : WindowData a b C_S K C_A) :
    Continuous fun p : Icc a b × Elliptic.X ℝ V => ((D.leaf p.1.2).normX V).size p.2 :=
  have hc : Continuous fun p : Icc a b × Elliptic.X ℝ V => (p.1, dX V p.2) :=
    continuous_fst.prodMk ((dX V).continuous.comp continuous_snd)
  ((D.normH_continuous V).comp hc).congr fun p => (D.leaf p.1.2).normX_dX p.2

end WindowData

section Bounds

/-- A bound for a sum in terms of the square root of the sum of squares, and conversely. -/
theorem square_sum_bounds {p q C s : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hC : 0 ≤ C) (hs : 0 ≤ C * s)
    (h₁ : s ≤ C * (p + q)) (h₂ : p + q ≤ C * s) :
    s ≤ 2 * C * √(p ^ 2 + q ^ 2) ∧ √(p ^ 2 + q ^ 2) ≤ 2 * C * s := by
  have hr := Real.sqrt_nonneg (p ^ 2 + q ^ 2)
  have hsq := Real.sq_sqrt (add_nonneg (sq_nonneg p) (sq_nonneg q))
  have hl : √(p ^ 2 + q ^ 2) ≤ p + q :=
    Real.sqrt_le_iff.mpr ⟨add_nonneg hp hq, by nlinarith [mul_nonneg hp hq]⟩
  have hu : p + q ≤ 2 * √(p ^ 2 + q ^ 2) :=
    abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (p - q)]) (by linarith) |>.2
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hu hC]
  · linarith

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The two norms of the classes of `X_g(V)`. -/
theorem CoordinateLeaf.isX_norms (S : CoordinateLeaf) {C₀ : ℝ} (hC : (S.normH V).const = C₀)
    {v : X → V} {w : Field X V 1} {h : Field X V 2} (hx : IsX S.riem v w h) {u : Elliptic.X ℝ V}
    (hu : v =ᵐ[volume] u.value) :
    Coulomb.normX S.riem w h ≤ 2 * C₀ * ‖u‖ ∧ ‖u‖ ≤ 2 * C₀ * Coulomb.normX S.riem w h := by
  have he := (S.isX_fields hx hu).2.2
  have hl : ‖u‖ ≤ C₀ * (S.normX V).size u := hC ▸ (S.normX V).lower u
  have hr : (S.normX V).size u ≤ C₀ * ‖u‖ := hC ▸ (S.normX V).upper u
  have hp : 0 ≤ C₀ := hC ▸ (S.normH V).const_pos.le
  have hn := mul_nonneg hp ((S.normX V).nonneg u)
  have hn' := mul_nonneg hp (norm_nonneg u)
  rw [he]
  constructor <;> linarith

/-- The two norms of the classes of `H¹_ext(g;V)`, with the square sum in the coordinates. -/
theorem CoordinateLeaf.isH1_norms (S : CoordinateLeaf) {C₀ : ℝ} (hC : (S.normH V).const = C₀)
    {F : Field X V 1} {G : Field X V 2} (h : IsH1 S.riem F G) {u : H1 ℝ (Form V)}
    (hu : ∀ᵐ x, F x = fieldOne u.value x) :
    normH1 S.riem F G ≤ 2 * C₀ * √(‖u.value‖ ^ 2 + ‖u.gradient‖ ^ 2) ∧
      √(‖u.value‖ ^ 2 + ‖u.gradient‖ ^ 2) ≤ 2 * C₀ * normH1 S.riem F G := by
  have he := (S.isH1_fields h hu).2
  have hl : ‖u‖ ≤ C₀ * (S.normH V).size u := hC ▸ (S.normH V).lower u
  have hr : (S.normH V).size u ≤ C₀ * ‖u‖ := hC ▸ (S.normH V).upper u
  have hp : 0 ≤ C₀ := hC ▸ (S.normH V).const_pos.le
  have hn := mul_nonneg hp ((S.normH V).nonneg u)
  rw [he]
  rw [H1.norm_eq] at hl hr
  exact square_sum_bounds (norm_nonneg _) (norm_nonneg _) hp hn hr hl

variable (V) in
/-- The spaces `X_g(V)` and `H¹_ext(g;V)` of one coordinate leaf. -/
theorem CoordinateLeaf.spaces (S : CoordinateLeaf) {C₀ : ℝ} (hC : (S.normH V).const = C₀) :
    ((∀ v : X → V, (∃ w h, IsX S.riem v w h) ↔ ∃ u : Elliptic.X ℝ V, v =ᵐ[volume] u.value) ∧
      ∀ (v : X → V) (w : Field X V 1) (h : Field X V 2), IsX S.riem v w h →
        ∀ u : Elliptic.X ℝ V, v =ᵐ[volume] u.value →
          ((∀ᵐ x, w x = fieldOne u.gradient x) ∧ (∀ᵐ x, h x = fieldTwo (S.covL V (dX V u)) x) ∧
            Coulomb.normX S.riem w h = (S.normX V).size u) ∧
          Coulomb.normX S.riem w h ≤ 2 * C₀ * ‖u‖ ∧ ‖u‖ ≤ 2 * C₀ * Coulomb.normX S.riem w h) ∧
    ((∀ F : Field X V 1, (∃ G, IsH1 S.riem F G) ↔
        ∃ u : H1 ℝ (Form V), ∀ᵐ x, F x = fieldOne u.value x) ∧
      ∀ (F : Field X V 1) (G : Field X V 2), IsH1 S.riem F G →
        ∀ u : H1 ℝ (Form V), (∀ᵐ x, F x = fieldOne u.value x) →
          ((∀ᵐ x, G x = fieldTwo (S.covL V u) x) ∧ normH1 S.riem F G = (S.normH V).size u) ∧
          normH1 S.riem F G ≤ 2 * C₀ * √(‖u.value‖ ^ 2 + ‖u.gradient‖ ^ 2) ∧
          √(‖u.value‖ ^ 2 + ‖u.gradient‖ ^ 2) ≤ 2 * C₀ * normH1 S.riem F G) ∧
    CompleteSpace (S.normX V).Space ∧ CompleteSpace (S.normH V).Space :=
  ⟨⟨S.isX_iff, fun _ _ _ hx _ hu => ⟨S.isX_fields hx hu, S.isX_norms hC hx hu⟩⟩,
    ⟨S.isH1_iff, fun _ _ h _ hu => ⟨S.isH1_fields h hu, S.isH1_norms hC h hu⟩⟩,
      EquivalentNorm.complete _, EquivalentNorm.complete _⟩

end Bounds

namespace WindowData

variable {a b C_S K C_A : ℝ} (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- Lemma `st:fd043-1:window-spaces`. On every leaf of a window the spaces `X_{g(t)}(V)` and
`H¹_ext(g(t);V)` consist of the classes of the coordinate spaces `X(V)` and `H¹(ℝ³;V³)`, their
derivatives are given by the coordinate derivatives, and the norms are equivalent with one
constant for all leaves. The spaces are complete in the intrinsic norms, and the norm of
`X_{g(t)}(V)` is continuous in the leaf and the class. -/
theorem window_spaces (D : WindowData a b C_S K C_A) : ∃ C : ℝ, 1 ≤ C ∧
    (∀ (t : ℝ) (ht : t ∈ Icc a b),
      ((∀ v : X → V, (∃ w h, IsX (D.riemannian ht) v w h) ↔
          ∃ u : Elliptic.X ℝ V, v =ᵐ[volume] u.value) ∧
        ∀ (v : X → V) (w : Field X V 1) (h : Field X V 2), IsX (D.riemannian ht) v w h →
          ∀ u : Elliptic.X ℝ V, v =ᵐ[volume] u.value →
            ((∀ᵐ x, w x = fieldOne u.gradient x) ∧
              (∀ᵐ x, h x = fieldTwo ((D.leaf ht).covL V (dX V u)) x) ∧
              normX (D.riemannian ht) w h = ((D.leaf ht).normX V).size u) ∧
            normX (D.riemannian ht) w h ≤ C * ‖u‖ ∧ ‖u‖ ≤ C * normX (D.riemannian ht) w h) ∧
      ((∀ F : Field X V 1, (∃ G, IsH1 (D.riemannian ht) F G) ↔
          ∃ u : H1 ℝ (Form V), ∀ᵐ x, F x = fieldOne u.value x) ∧
        ∀ (F : Field X V 1) (G : Field X V 2), IsH1 (D.riemannian ht) F G →
          ∀ u : H1 ℝ (Form V), (∀ᵐ x, F x = fieldOne u.value x) →
            ((∀ᵐ x, G x = fieldTwo ((D.leaf ht).covL V u) x) ∧
              normH1 (D.riemannian ht) F G = ((D.leaf ht).normH V).size u) ∧
            normH1 (D.riemannian ht) F G ≤ C * √(‖u.value‖ ^ 2 + ‖u.gradient‖ ^ 2) ∧
            √(‖u.value‖ ^ 2 + ‖u.gradient‖ ^ 2) ≤ C * normH1 (D.riemannian ht) F G) ∧
      CompleteSpace ((D.leaf ht).normX V).Space ∧ CompleteSpace ((D.leaf ht).normH V).Space) ∧
    Continuous fun p : Icc a b × Elliptic.X ℝ V => ((D.leaf p.1.2).normX V).size p.2 := by
  have hc := D.const_eq V
  obtain ⟨C₀, h₀, hC⟩ := hc
  have h₁ : 1 ≤ 2 * C₀ := by linarith
  refine ⟨2 * C₀, h₁, ?_, ?_⟩
  · intro t ht
    have h := (D.leaf ht).spaces V (hC t ht)
    exact h
  · exact D.normX_continuous V

end WindowData
end Curvature.Coulomb
