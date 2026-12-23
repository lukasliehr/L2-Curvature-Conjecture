import Curvature.LowReference.Calculus
import Curvature.LowReference.CrossingCoefficients
import Curvature.Terminal.WindowSize

/-!
# Norms of coefficient paths

For `st:fm198-1:coordinate-curvature`. The norms of `C^r([a,b];C_b^m)` and `C^r([a,b];H^m(dx))` are
extended numbers, finite exactly for the paths of these classes. Linear maps, products,
derivatives and the embedding `H^{m+2} → C_b^m` are bounded for them with constants which depend on
the two orders and on the linear maps alone, and not on the interval.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal ContDiff Topology
noncomputable section

namespace Curvature.Terminal

open Connection.Buffer (Path)

section Time

variable {Y Z W : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [NormedAddCommGroup W] [NormedSpace ℝ W] {a b t : ℝ} {r : ℕ}
    {y y' : ℝ → Y} {z : ℝ → Z}

theorem path_contDiffOn (hab : a < b) {k : ℕ∞} : Path a b k y ↔ ContDiffOn ℝ k y (Icc a b) := by
  rw [Connection.Buffer.Path,if_neg hab.ne]

theorem timeNorm_congr (h : EqOn y y' (Icc a b)) : timeNorm a b r y = timeNorm a b r y' :=
  Finset.sum_congr rfl fun j _ => biSup_congr fun t ht => by rw [iteratedDerivWithin_congr h ht]

theorem timeNorm_mono {r' : ℕ} (h : r ≤ r') : timeNorm a b r y ≤ timeNorm a b r' y :=
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (Nat.succ_le_succ h))

theorem le_timeNorm {j : ℕ} (hj : j ≤ r) (ht : t ∈ Icc a b) :
    ‖iteratedDerivWithin j y (Icc a b) t‖ₑ ≤ timeNorm a b r y :=
  (le_iSup₂ (f := fun t (_ : t ∈ Icc a b) => ‖iteratedDerivWithin j y (Icc a b) t‖ₑ) t ht).trans
    (Finset.single_le_sum (f := fun j => ⨆ t ∈ Icc a b, ‖iteratedDerivWithin j y (Icc a b) t‖ₑ)
      (fun _ _ => zero_le) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))

theorem timeNorm_le {C : ℝ≥0∞}
    (h : ∀ j ≤ r, ∀ t ∈ Icc a b, ‖iteratedDerivWithin j y (Icc a b) t‖ₑ ≤ C) :
    timeNorm a b r y ≤ (r+1) * C := by
  refine (Finset.sum_le_card_nsmul _ _ C fun j hj => iSup₂_le fun t ht =>
    h j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) t ht).trans (le_of_eq ?_)
  rw [Finset.card_range,nsmul_eq_mul]
  push_cast
  rfl

theorem timeNorm_const (c : Y) : timeNorm a b r (fun _ => c) ≤ (r+1) * ‖c‖ₑ :=
  timeNorm_le fun j _ t _ => by
    rw [iteratedDerivWithin_const]
    split_ifs
    · exact le_rfl
    · simp

theorem timeNorm_derivative : timeNorm a b r (derivWithin y (Icc a b)) ≤ timeNorm a b (r+1) y := by
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
    ((le_self_add).trans (Finset.sum_range_succ' _ (r+1)).ge)
  simp only [iteratedDerivWithin_succ']

theorem timeNorm_add (hab : a < b) {y₁ y₂ : ℝ → Y} (h₁ : Path a b r y₁) (h₂ : Path a b r y₂) :
    timeNorm a b r (fun t => y₁ t + y₂ t) ≤ timeNorm a b r y₁ + timeNorm a b r y₂ := by
  rw [path_contDiffOn hab] at h₁ h₂
  rw [timeNorm,timeNorm,timeNorm,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j hj => iSup₂_le fun t ht => ?_
  have hj' : ((j : ℕ∞ω)) ≤ ((r : ℕ∞) : ℕ∞ω) := by
    exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [iteratedDerivWithin_fun_add ht (uniqueDiffOn_Icc hab) ((h₁ t ht).of_le hj')
    ((h₂ t ht).of_le hj')]
  exact (enorm_add_le _ _).trans (add_le_add
    (le_iSup₂ (f := fun t (_ : t ∈ Icc a b) => ‖iteratedDerivWithin j y₁ (Icc a b) t‖ₑ) t ht)
    (le_iSup₂ (f := fun t (_ : t ∈ Icc a b) => ‖iteratedDerivWithin j y₂ (Icc a b) t‖ₑ) t ht))

/-- The Leibniz rule for a bounded bilinear map. -/
theorem timeNorm_bilinear (B : Y →L[ℝ] Z →L[ℝ] W) (r : ℕ) : ∃ C : ℝ≥0, ∀ {a b : ℝ} (_ : a < b)
    {y : ℝ → Y} {z : ℝ → Z}, Path a b r y → Path a b r z →
      timeNorm a b r (fun t => B (y t) (z t)) ≤ C * (timeNorm a b r y * timeNorm a b r z) := by
  refine ⟨(r+1) * (‖B‖₊ * 2^r),fun {a b} hab {y z} hy hz => ?_⟩
  rw [path_contDiffOn hab] at hy hz
  refine (timeNorm_le (C := ‖B‖₊ * (2^r * (timeNorm a b r y * timeNorm a b r z)))
    fun j hj t ht => ?_).trans_eq (by push_cast; ring)
  have h := B.norm_iteratedFDerivWithin_le_of_bilinear hy hz (uniqueDiffOn_Icc hab) ht (n := j)
    (by exact_mod_cast hj)
  simp only [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin] at h
  rw [← coe_nnnorm B] at h
  rw [← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal h).trans ?_
  rw [ENNReal.ofReal_mul ‖B‖₊.coe_nonneg,ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
  refine mul_le_mul_right ?_ _
  have hs (i : ℕ) (hi : i ∈ Finset.range (j+1)) :
      ENNReal.ofReal ((j.choose i : ℝ) * ‖iteratedDerivWithin i y (Icc a b) t‖ *
        ‖iteratedDerivWithin (j-i) z (Icc a b) t‖) ≤
      (j.choose i : ℝ≥0∞) * (timeNorm a b r y * timeNorm a b r z) := by
    have hi' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [mul_assoc,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,
      ENNReal.ofReal_mul (norm_nonneg _),ofReal_norm,ofReal_norm]
    exact mul_le_mul_right (mul_le_mul' (le_timeNorm (hi'.trans hj) ht)
      (le_timeNorm ((Nat.sub_le _ _).trans hj) ht)) _
  refine (Finset.sum_le_sum hs).trans ?_
  rw [← Finset.sum_mul,← Nat.cast_sum,Nat.sum_range_choose]
  refine mul_le_mul_left ?_ _
  push_cast
  exact pow_le_pow_right₀ one_le_two hj

theorem timeNorm_linear (L : Y →L[ℝ] Z) (r : ℕ) : ∃ C : ℝ≥0, ∀ {a b : ℝ} (_ : a < b)
    {y : ℝ → Y}, Path a b r y → timeNorm a b r (fun t => L (y t)) ≤ C * timeNorm a b r y := by
  refine ⟨(r+1) * ‖L‖₊,fun {a b} hab {y} hy => ?_⟩
  rw [path_contDiffOn hab] at hy
  refine (timeNorm_le (C := ‖L‖₊ * timeNorm a b r y) fun j hj t ht => ?_).trans_eq
    (by push_cast; ring)
  have h := L.iteratedFDerivWithin_comp_left (hy t ht) (uniqueDiffOn_Icc hab) ht (i := j)
    (by exact_mod_cast hj)
  have hn : ‖iteratedDerivWithin j (fun t => L (y t)) (Icc a b) t‖ ≤
      ‖L‖₊ * ‖iteratedDerivWithin j y (Icc a b) t‖ := by
    rw [← norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
      ← norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
    exact (congrArg norm h).trans_le (L.norm_compContinuousMultilinearMap_le _)
  rw [← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal hn).trans ?_
  rw [ENNReal.ofReal_mul ‖L‖₊.coe_nonneg,ENNReal.ofReal_coe_nnreal,ofReal_norm]
  exact mul_le_mul_right (le_timeNorm hj ht) _

theorem path_order (h : Path a b ⊤ y) (r : ℕ) : Path a b r y := by
  rw [Connection.Buffer.Path] at h ⊢
  have hr : (((r : ℕ∞) : ℕ∞ω)) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := WithTop.coe_le_coe.mpr le_top
  split_ifs with he
  · rw [if_pos he] at h
    exact h.of_le hr
  · rw [if_neg he] at h
    exact h.of_le hr

end Time

open Connection.Buffer (Cb H)
open Coulomb.Window (BoundedPath SobolevPath)
open Harmonic (X)
open Sobolev (axis)

variable {U V W : Type*} [NormedAddCommGroup U] [NormedAddCommGroup V] [NormedAddCommGroup W]
    {a b : ℝ} {r m : ℕ}

section Bounded

variable [NormedSpace ℝ U] [NormedSpace ℝ V] [NormedSpace ℝ W]

/-- The norm of `C^r([a,b];C_b^m)`. It is infinite if f is not a path of this class. -/
def boundedNorm (a b : ℝ) (r m : ℕ) (f : ℝ → X → V) : ℝ≥0∞ :=
  ⨅ (F : ℝ → Cb m V) (_ : Path a b r F ∧ ∀ t ∈ Icc a b, Cb.field (F t) = f t), timeNorm a b r F

/-- The norm is the norm of the path which represents f. -/
theorem boundedNorm_eq {f : ℝ → X → V} {F : ℝ → Cb m V} (hF : Path a b r F)
    (he : ∀ t ∈ Icc a b, Cb.field (F t) = f t) : boundedNorm a b r m f = timeNorm a b r F :=
  le_antisymm (iInf₂_le F ⟨hF,he⟩) (le_iInf₂ fun _ hG =>
    (timeNorm_congr fun t ht => Cb.ext ((he t ht).trans (hG.2 t ht).symm)).le)

theorem boundedNorm_finite (hab : a < b) {f : ℝ → X → V} :
    boundedNorm a b r m f < ⊤ ↔ BoundedPath a b r m f := by
  refine ⟨fun h => ?_,fun ⟨F,hF,he⟩ => (boundedNorm_eq hF he).trans_lt (timeNorm_finite hab hF)⟩
  obtain ⟨F,h⟩ := iInf_lt_iff.mp h
  obtain ⟨hF,-⟩ := iInf_lt_iff.mp h
  exact ⟨F,hF⟩

theorem boundedNorm_apply₂ (T : U →L[ℝ] V →L[ℝ] W) (r m : ℕ) : ∃ C : ℝ≥0, ∀ {a b : ℝ} (_ : a < b)
    {f : ℝ → X → U} {g : ℝ → X → V}, BoundedPath a b r m f → BoundedPath a b r m g →
      boundedNorm a b r m (fun t x => T (f t x) (g t x)) ≤
        C * (boundedNorm a b r m f * boundedNorm a b r m g) := by
  obtain ⟨C,hC⟩ := timeNorm_bilinear (Cb.multiply m T) r
  refine ⟨C,fun {a b} hab {f g} ⟨F,hF,hf⟩ ⟨G,hG,hg⟩ => ?_⟩
  rw [boundedNorm_eq hF hf,boundedNorm_eq hG hg]
  refine (boundedNorm_eq (Coulomb.Window.path_bilinear (Cb.multiply m T) hF hG)
    fun t ht => ?_).trans_le (hC hab hF hG)
  exact (Cb.multiply_apply T (F t) (G t)).trans (by rw [hf t ht,hg t ht])

theorem boundedNorm_add (hab : a < b) {f g : ℝ → X → V} (hf : BoundedPath a b r m f)
    (hg : BoundedPath a b r m g) : boundedNorm a b r m (fun t x => f t x + g t x) ≤
      boundedNorm a b r m f + boundedNorm a b r m g := by
  obtain ⟨F,hF,hf⟩ := hf
  obtain ⟨G,hG,hg⟩ := hg
  rw [boundedNorm_eq hF hf,boundedNorm_eq hG hg]
  exact (boundedNorm_eq (Coulomb.Window.path_add hF hG) fun t ht => by
    rw [← hf t ht,← hg t ht]; rfl).trans_le (timeNorm_add hab hF hG)

theorem boundedNorm_const (c : V) (r m : ℕ) : ∃ C : ℝ≥0, ∀ a b : ℝ,
    boundedNorm a b r m (fun _ (_ : X) => c) ≤ C := by
  obtain ⟨u,hu⟩ : ∃ u : Cb m V, Cb.field u = fun _ : X => c :=
    (Cb.exists_iff m _).mpr ⟨contDiff_const,fun α => by
      obtain ⟨c',hc⟩ := Coulomb.Window.derivs_const α.val c
      exact ⟨‖c'‖,fun x => by rw [hc]⟩⟩
  refine ⟨(r+1) * ‖u‖₊,fun a b => (boundedNorm_eq (Coulomb.Window.path_const u a b) fun _ _ =>
    hu).trans_le ((timeNorm_const u).trans_eq ?_)⟩
  push_cast
  rfl

/-- The partial derivatives lose one spatial order. -/
theorem boundedNorm_partial (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (r m : ℕ)
    (i : Fin 3) : ∃ C : ℝ≥0, ∀ {a b : ℝ} (_ : a < b) {f : ℝ → X → V}, BoundedPath a b r (m+1) f →
      boundedNorm a b r m (fun t x => fderiv ℝ (f t) x (axis i)) ≤
        C * boundedNorm a b r (m+1) f := by
  have hd : Weighted.degree (Mixed.unitIndex i) + m ≤ m+1 := by rw [Weighted.degree_unit]; omega
  obtain ⟨C,hC⟩ := timeNorm_linear (Cb.derivative (E := V) hd) r
  refine ⟨C,fun {a b} hab {f} ⟨F,hF,he⟩ => ?_⟩
  rw [boundedNorm_eq hF he]
  refine (boundedNorm_eq (Coulomb.Window.path_linear hF (Cb.derivative hd)) fun t ht =>
    funext fun x => ?_).trans_le (hC hab hF)
  have hs := Connection.Buffer.step (r := m+1) (α := 0) (Cb.regular (F t)) (by simp) i x
  rw [zero_add,Mixed.derivs_zero] at hs
  exact (congrFun (Cb.derivative_field hd (F t)) x).trans (hs.trans (by rw [he t ht]))

end Bounded

section Square

variable [NormedSpace ℝ U] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W]

/-- The norm of `C^r([a,b];H^m(dx))`. It is infinite if f is not a path of this class. -/
def sobolevNorm (a b : ℝ) (r m : ℕ) (f : ℝ → X → V) : ℝ≥0∞ :=
  ⨅ (F : ℝ → H m V) (_ : Path a b r F ∧ ∀ t ∈ Icc a b, H.value m (F t) =ᵐ[volume] f t),
    timeNorm a b r F

theorem sobolevNorm_eq {f : ℝ → X → V} {F : ℝ → H m V} (hF : Path a b r F)
    (he : ∀ t ∈ Icc a b, H.value m (F t) =ᵐ[volume] f t) :
    sobolevNorm a b r m f = timeNorm a b r F :=
  le_antisymm (iInf₂_le F ⟨hF,he⟩) (le_iInf₂ fun _ hG =>
    (timeNorm_congr fun t ht => H.ext (Lp.ext ((he t ht).trans (hG.2 t ht).symm))).le)

theorem sobolevNorm_finite (hab : a < b) {f : ℝ → X → V} :
    sobolevNorm a b r m f < ⊤ ↔ SobolevPath a b r m f := by
  refine ⟨fun h => ?_,fun ⟨F,hF,he⟩ => (sobolevNorm_eq hF he).trans_lt (timeNorm_finite hab hF)⟩
  obtain ⟨F,h⟩ := iInf_lt_iff.mp h
  obtain ⟨hF,-⟩ := iInf_lt_iff.mp h
  exact ⟨F,hF⟩

/-- The product of a path in `C_b^m` and a path in `H^m`. -/
theorem sobolevNorm_apply₂ (T : U →L[ℝ] V →L[ℝ] W) (r m : ℕ) : ∃ C : ℝ≥0, ∀ {a b : ℝ} (_ : a < b)
    {f : ℝ → X → U} {g : ℝ → X → V}, BoundedPath a b r m f → SobolevPath a b r m g →
      sobolevNorm a b r m (fun t x => T (f t x) (g t x)) ≤
        C * (boundedNorm a b r m f * sobolevNorm a b r m g) := by
  obtain ⟨C,hC⟩ := timeNorm_bilinear (H.multiply m T) r
  refine ⟨C,fun {a b} hab {f g} ⟨F,hF,hf⟩ ⟨G,hG,hg⟩ => ?_⟩
  rw [boundedNorm_eq hF hf,sobolevNorm_eq hG hg]
  refine (sobolevNorm_eq (Coulomb.Window.path_bilinear (H.multiply m T) hF hG)
    fun t ht => ?_).trans_le (hC hab hF hG)
  filter_upwards [H.multiply_ae T (F t) (G t),hg t ht] with x h₁ h₂
  exact h₁.trans (by rw [h₂,hf t ht])

theorem sobolevNorm_add (hab : a < b) {f g : ℝ → X → V} (hf : SobolevPath a b r m f)
    (hg : SobolevPath a b r m g) : sobolevNorm a b r m (fun t x => f t x + g t x) ≤
      sobolevNorm a b r m f + sobolevNorm a b r m g := by
  obtain ⟨F,hF,hf⟩ := hf
  obtain ⟨G,hG,hg⟩ := hg
  rw [sobolevNorm_eq hF hf,sobolevNorm_eq hG hg]
  refine (sobolevNorm_eq (Coulomb.Window.path_add hF hG) fun t ht => ?_).trans_le
    (timeNorm_add hab hF hG)
  rw [map_add]
  filter_upwards [hf t ht,hg t ht,Lp.coeFn_add (H.value m (F t)) (H.value m (G t))] with x h₁ h₂ h
  rw [h,Pi.add_apply,h₁,h₂]

theorem sobolevNorm_zero : sobolevNorm a b r m (fun _ (_ : X) => (0:V)) = 0 := by
  refine (sobolevNorm_eq (Coulomb.Window.path_const (0 : H m V) a b) fun t _ => ?_).trans
    (le_antisymm ((timeNorm_const _).trans_eq (by
      rw [← ofReal_norm,norm_zero,ENNReal.ofReal_zero,mul_zero])) zero_le)
  rw [map_zero]
  exact Lp.coeFn_zero _ _ _

/-- The partial derivatives of smooth slices lose one spatial order. -/
theorem sobolevNorm_partial (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (r m : ℕ) (i : Fin 3) : ∃ C : ℝ≥0, ∀ {a b : ℝ} (_ : a < b)
    {f : ℝ → X → V}, SobolevPath a b r (m+1) f → (∀ t ∈ Icc a b, ContDiff ℝ ∞ (f t)) →
      sobolevNorm a b r m (fun t x => fderiv ℝ (f t) x (axis i)) ≤
        C * sobolevNorm a b r (m+1) f := by
  letI := FiniteDimensional.complete ℝ V
  have hd : Weighted.degree (Mixed.unitIndex i) + m ≤ m+1 := by rw [Weighted.degree_unit]; omega
  obtain ⟨C,hC⟩ := timeNorm_linear (H.derivative (E := V) hd) r
  refine ⟨C,fun {a b} hab {f} ⟨F,hF,he⟩ hs => ?_⟩
  rw [sobolevNorm_eq hF he]
  refine (sobolevNorm_eq (Coulomb.Window.path_linear hF (H.derivative hd))
    fun t ht => ?_).trans_le (hC hab hF)
  have h₁ := H.derivative_weak hd (F t)
  have h₂ : Sobolev.HasWeakPartial ⊤ (Mixed.unitIndex i) (f t)
      fun x => fderiv ℝ (f t) x (axis i) := by
    rw [Sobolev.HasWeakPartial,Weighted.coordinateDirections_unit]
    exact Sobolev.directional_weak (vs := [axis i])
      (((hs t ht).of_le (m := ((1:ℕ) : ℕ∞ω)) (by simp)).contDiffOn) (by simp)
  have h₃ := (h₁.congr (by simpa using he t ht) .rfl).unique h₂
  rwa [TopologicalSpace.Opens.coe_top,Measure.restrict_univ] at h₃

/-- The embedding of `H^{m+2}` into `C_b^m` on continuous slices. -/
theorem boundedNorm_embedding (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (r m : ℕ) : ∃ C : ℝ≥0, ∀ {a b : ℝ} (_ : a < b) {f : ℝ → X → V},
      SobolevPath a b r (m+2) f → (∀ t ∈ Icc a b, Continuous (f t)) →
        boundedNorm a b r m f ≤ C * sobolevNorm a b r (m+2) f := by
  obtain ⟨C,hC⟩ := timeNorm_linear (H.embedding (E := V) m) r
  refine ⟨C,fun {a b} hab {f} ⟨F,hF,he⟩ hc => ?_⟩
  rw [sobolevNorm_eq hF he]
  exact (boundedNorm_eq (Coulomb.Window.path_linear hF (H.embedding m)) fun t ht =>
    LowReference.continuous_unique (Cb.regular _).continuous (hc t ht)
      ((H.embedding_ae (F t)).trans (he t ht))).trans_le (hC hab hF)

end Square

open LowReference (ClassC ClassH timeDerivative)

/-- The time derivative takes one time order. -/
theorem boundedNorm_time [NormedSpace ℝ V] (hab : a < b) {f : Bel.ChartPoint → V}
    (h : ClassC a b f) : boundedNorm a b r m (fun t x => timeDerivative a b f (t,x)) ≤
      boundedNorm a b (r+1) m fun t x => f (t,x) := by
  obtain ⟨F,hF,he⟩ := h.path m
  obtain ⟨hd,hs⟩ := LowReference.bounded_step hab h.smooth hF he
  rw [boundedNorm_eq (path_order hF (r+1)) he,boundedNorm_eq (path_order hd r) hs]
  exact timeNorm_derivative

theorem sobolevNorm_time [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (hab : a < b)
    {f : Bel.ChartPoint → V} (h : ClassH a b f) :
    sobolevNorm a b r m (fun t x => timeDerivative a b f (t,x)) ≤
      sobolevNorm a b (r+1) m fun t x => f (t,x) := by
  obtain ⟨F,hF,he⟩ := h.path m
  obtain ⟨hd,hs⟩ := LowReference.square_step hab h.smooth hF he
  rw [sobolevNorm_eq (path_order hF (r+1)) he,sobolevNorm_eq (path_order hd r) hs]
  exact timeNorm_derivative

end Curvature.Terminal
