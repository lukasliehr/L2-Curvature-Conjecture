import Curvature.Connection.Temporal.Improvement.Integration

/-!
# Temporal connection improvement on the reference product

Theorem `st:a20-temporal-connection:improvement`. The thresholds and the constant are chosen for
`K₀` and the dyadic radius `R_* = 2^j`, before the datum. The entries `w` of `(Tq,b)` satisfy the
signed equations with inputs of the sizes `M m²` and `m²`, where `m = Mε`. For almost every time
`w(t)` is the unique normalized solution of its leaf equation. The array `A₀` has size `m²` in the
norms of the first sum and size `M m² = M³ε²` in those of the second sum.
-/

open Filter MeasureTheory Module Set Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Connection.Temporal.Improvement

open Bel (ChartPoint)
open Connection.Family (F₁ F₂)
open Green (Covector)
open Harmonic (X laplacian volumeMeasure)
open LeafInverse (inverseCost inverseCost_ge_one)
open Optical.Lapse
open Optical.Lapse.Framed (len len_nonneg)
open Optical.NormalizedPhase.Interval

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "S" => 𝓘(ℝ,X)

variable {s : ℝ}

/-- The entry `w(t)` is the normalized solution in `L^p(μ_t)` with gradient in `L^s(μ_t)` of the
leaf equation of `st:a25-leaf-inverse:inverse` at `σ = 1` with the scalar input `G(t)` and the frame
input `(G_l(t))`. The inputs are in `L^r` and `L^s`, and every solution of this class agrees with
`w(t)` and its gradient. -/
structure IsNormalizedEntry (D : LocalProduct s) {t : ℝ} (ht : t ∈ Icc 0 s) (i : SourceIndex) :
    Prop where
  source : MemLp (fun x => D.source i (t,x)) rE (volumeMeasure (D.leaf_riemannian ht))
  flux : MemLp (fun x => (WithLp.toLp 2 fun l => D.flux i l (t,x) : X)) sE
    (volumeMeasure (D.leaf_riemannian ht))
  solution : NormalizedSolution (D.leafBasis ht) (D.leaf_riemannian ht) (fun x => D.source i (t,x))
    (fun x => WithLp.toLp 2 fun l => D.flux i l (t,x)) (fun x => D.entryW i (t,x))
      (mvfderiv S fun x => D.entryW i (t,x))
  unique : ∀ (u : X → ℝ) (q : Covector X),
    NormalizedSolution (D.leafBasis ht) (D.leaf_riemannian ht) (fun x => D.source i (t,x))
      (fun x => WithLp.toLp 2 fun l => D.flux i l (t,x)) u q →
    u =ᵐ[volumeMeasure (D.leaf_riemannian ht)] (fun x => D.entryW i (t,x)) ∧
      ∀ᵐ x ∂volumeMeasure (D.leaf_riemannian ht), q x = mvfderiv S (fun x => D.entryW i (t,x)) x

theorem normalized_entry (D : LocalProduct s) {t : ℝ} (ht : t ∈ Icc 0 s) (i : SourceIndex) {γ : ℝ}
    (H : InverseHypotheses cartesian (D.leafBasis ht) (D.leaf_riemannian ht) γ)
    (h : FiniteSlice D.toFramed t i) : IsNormalizedEntry D ht i :=
  have h₁ := inputs_memLp D ht i h
  ⟨h₁.1,h₁.2.1,entry_normalized D ht i h,fun _ _ h' =>
    normalized_unique H h₁.1 h₁.2.1 (entry_normalized D ht i h) h'⟩

/-- The sum over the twelve entries, with the factor `24` of the text. -/
private theorem rate_cost {c g a m M : ℝ} (hc : 0 ≤ c) (hg : 0 ≤ g) (ha : 0 ≤ a)
    (hM : 1 ≤ M) : 12 * ((1+c) * (a * (g*m^2 + g*(M*m^2)))) ≤ 24*(1+c)*a*g * (M*m^2) := by
  have h₁ : m^2 ≤ M*m^2 := le_mul_of_one_le_left (sq_nonneg m) hM
  have h₂ : 0 ≤ (1+c)*a*g := mul_nonneg (mul_nonneg (by linarith) ha) hg
  have h₃ := mul_le_mul_of_nonneg_left h₁ h₂
  linarith

/-- The size `L` of `(Tq,b)` is at most `C_W M m²`. -/
theorem rotationSize_bound (D : LocalProduct s) {g m M : ℝ} (hg : 0 ≤ g) (hM : 1 ≤ M)
    (h : D.rotationSize ≤ ∑ i : SourceIndex, (1 + ENNReal.ofReal valueCost) *
      (ENNReal.ofReal (inverseCost 2) * (D.mixed 2 rE (fun _ : Unit => D.source i) +
        ∑ l, D.mixed 2 sE (fun _ : Unit => D.flux i l))))
    (h₁ : ∀ i, D.mixed 2 rE (fun _ : Unit => D.source i) ≤ ENNReal.ofReal (g*m^2))
    (h₂ : ∀ i, ∑ l, D.mixed 2 sE (fun _ : Unit => D.flux i l) ≤ ENNReal.ofReal (g*(M*m^2))) :
    D.rotationSize ≤ ENNReal.ofReal (24*(1+valueCost)*inverseCost 2*g * (M*m^2)) := by
  have hc := valueCost_nonneg
  have ha : 0 ≤ inverseCost 2 := zero_le_one.trans (inverseCost_ge_one 2)
  have g₁ : 0 ≤ g*m^2 := mul_nonneg hg (sq_nonneg m)
  have g₂ : 0 ≤ g*(M*m^2) :=
    mul_nonneg hg (mul_nonneg (zero_le_one.trans hM) (sq_nonneg m))
  have hcard : Fintype.card SourceIndex = 12 := by decide
  have hi (i : SourceIndex) : (1 + ENNReal.ofReal valueCost) * (ENNReal.ofReal (inverseCost 2) *
      (D.mixed 2 rE (fun _ : Unit => D.source i) +
        ∑ l, D.mixed 2 sE (fun _ : Unit => D.flux i l))) ≤
      ENNReal.ofReal ((1+valueCost) * (inverseCost 2 * (g*m^2 + g*(M*m^2)))) := by
    rw [ENNReal.ofReal_mul (by linarith),ENNReal.ofReal_mul ha,
      ENNReal.ofReal_add zero_le_one hc,ENNReal.ofReal_one]
    exact mul_le_mul_right (mul_le_mul_right (add_le_ofReal g₁ g₂ (h₁ i) (h₂ i)) _) _
  refine (h.trans (Finset.sum_le_sum fun i _ => hi i)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,hcard,nsmul_eq_mul,Nat.cast_ofNat,← ENNReal.ofReal_ofNat 12,
    ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (rate_cost hc hg ha hM)

/-- The conversion to `TA₀` with the constant `C_conv = 3`. -/
theorem temporal_conversion (D : LocalProduct s) {b w c m M : ℝ} (hb : 0 ≤ b) (hw : 0 ≤ w)
    (hc : 0 ≤ c) (hM : 1 ≤ M) (ha : D.mixed ⊤ 3 D.a ≤ ENNReal.ofReal b)
    (hL : D.rotationSize ≤ ENNReal.ofReal (w*(M*m^2)))
    (z₁ : D.mixed 2 pE D.correction ≤ ENNReal.ofReal (c*m^2))
    (z₂ : D.mixed 2 sE (D.d D.correction) ≤ ENNReal.ofReal (c*(M*m^2)))
    (h : D.mixed 2 pE D.Y + D.mixed 2 sE (D.d D.Y) ≤ 3 * ((1 + D.mixed ⊤ 3 D.a) * D.rotationSize +
      D.mixed 2 pE D.correction + D.mixed 2 sE (D.d D.correction))) :
    D.mixed 2 pE D.Y + D.mixed 2 sE (D.d D.Y) ≤
      ENNReal.ofReal (3*((1+b)*w + 2*c) * (M*m^2)) := by
  have hq : 0 ≤ M*m^2 := mul_nonneg (zero_le_one.trans hM) (sq_nonneg m)
  have h₁ : m^2 ≤ M*m^2 := le_mul_of_one_le_left (sq_nonneg m) hM
  have z₁' : D.mixed 2 pE D.correction ≤ ENNReal.ofReal (c*(M*m^2)) :=
    z₁.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h₁ hc))
  have hp : (1 + D.mixed ⊤ 3 D.a) * D.rotationSize ≤ ENNReal.ofReal ((1+b)*(w*(M*m^2))) := by
    rw [ENNReal.ofReal_mul (by linarith),ENNReal.ofReal_add zero_le_one hb,ENNReal.ofReal_one]
    exact mul_le_mul' (add_le_add_right ha 1) hL
  have e₁ : 0 ≤ (1+b)*(w*(M*m^2)) := mul_nonneg (by linarith) (mul_nonneg hw hq)
  have e₂ : 0 ≤ c*(M*m^2) := mul_nonneg hc hq
  refine (h.trans (mul_le_mul_right (add_le_ofReal (add_nonneg e₁ e₂) e₂
    (add_le_ofReal e₁ e₂ hp z₁') z₂) 3)).trans_eq ?_
  rw [← ENNReal.ofReal_ofNat 3,← ENNReal.ofReal_mul zero_le_three]
  congr 1
  ring

/-- **Theorem** `st:a20-temporal-connection:improvement`. The size `m` is `M*ε` and the radius of
the Hessian estimates is `R_* = 2^j`. The fields `D.entryW i` are the entries of `(Tq,b)`, and
`D.source i`, `D.flux i l` are the evaluations `G`, `G_l` of the fixed signed lists. -/
theorem temporal_improvement {K₀ : ℝ} (hK₀ : 1 ≤ K₀) (j : ℕ) :
    ∃ d₀ m₀ C : ℝ, 0 < d₀ ∧ 0 < m₀ ∧ 1 ≤ C ∧
      ∀ {s M ε d : ℝ} (D : ReferenceData K₀ s M ε d), d ≤ d₀ → M*ε ≤ m₀ →
        (∀ i : SourceIndex,
          (ContDiffOn ℝ ∞ (D.source i) (slab s) ∧ ∀ l, ContDiffOn ℝ ∞ (D.flux i l) (slab s)) ∧
          (D.source i ∘ incl ∈
              (Framed.setting D.maximal).cls (Framed.setting D.maximal).laurent F₁ ∧
            ∀ l, D.flux i l ∘ incl ∈
              (Framed.setting D.maximal).cls (Framed.setting D.maximal).laurent F₂) ∧
          (∀ {t : ℝ} (ht : t ∈ Icc 0 s) (x : X),
            laplacian (D.leaf_riemannian ht) (fun y => D.entryW i (t,y)) x =
              ∑ l, D.ds (D.flux i l) l (t,x) + D.source i (t,x)) ∧
          ∑ l, D.mixed 2 sE (fun _ : Unit => D.flux i l) ≤ ENNReal.ofReal (C*(M*(M*ε)^2)) ∧
          D.mixed 2 rE (fun _ : Unit => D.source i) ≤ ENNReal.ofReal (C*(M*ε)^2)) ∧
        (∀ᵐ t ∂(volume : Measure ℝ), ∀ (ht : t ∈ Ioo 0 s) (i : SourceIndex),
          IsNormalizedEntry D.toLocalProduct (Ioo_subset_Icc_self ht) i) ∧
        (∀ z ∈ slab s, len D.pairs₀ z ≤ C*(M*ε)^2) ∧
        D.mixed ⊤ 4 D.pairs₀ + eLpNorm (fun t => D.leafSize t 2 (D.d D.pairs₀) +
            D.leafSize t 3 (D.d D.pairs₀)) ⊤ (volume.restrict (Icc 0 s)) +
          D.mixed ⊤ (3/2) (D.d (D.d D.pairs₀)) ≤ ENNReal.ofReal (C*(M*ε)^2) ∧
        D.mixed 2 ⊤ D.pairs₀ + D.mixed 2 pE D.Y + D.mixed 2 sE (D.d D.Y) ≤
          ENNReal.ofReal (C*(M*(M*ε)^2)) ∧
        C*(M*(M*ε)^2) = C*(M^3*ε^2) := by
  obtain ⟨d₀,m₀,B,C₁,hd₀,hm₀,hm₁,hB,hC₁,inputs⟩ := reference_inputs hK₀ j
  obtain ⟨Z,hZ,prov⟩ := provisional_classes hB
  obtain ⟨g,hg⟩ : ∃ g, g = 12 * sourceConstant.{0,0,0} * (2*B+1)^4 := ⟨_,rfl⟩
  obtain ⟨w,hw⟩ : ∃ w, w = 24*(1+valueCost)*inverseCost 2*g := ⟨_,rfl⟩
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hZ₀ : 0 ≤ Z := zero_le_one.trans hZ
  have hC₀ : 0 ≤ C₁ := zero_le_one.trans hC₁
  have hs₀ : 0 ≤ sourceConstant.{0,0,0} := zero_le_one.trans source_dominated.{0,0,0}.one_le
  have hg₀ : 0 ≤ g := hg ▸ mul_nonneg (mul_nonneg (by norm_num) hs₀) (by positivity)
  have hw₀ : 0 ≤ w := hw ▸ mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
    (by linarith [valueCost_nonneg])) (zero_le_one.trans (inverseCost_ge_one 2))) hg₀
  have hc₀ : 0 ≤ 3*((1+B)*w + 2*Z) :=
    mul_nonneg zero_le_three (add_nonneg (mul_nonneg (by linarith) hw₀) (by linarith))
  obtain ⟨C,hC⟩ : ∃ C, C = g + 3*C₁ + (C₁ + 3*((1+B)*w + 2*Z)) := ⟨_,rfl⟩
  have c₁ : g ≤ C := by linarith
  have c₂ : 3*C₁ ≤ C := by linarith
  have c₃ : C₁ + 3*((1+B)*w + 2*Z) ≤ C := by linarith
  refine ⟨d₀,m₀,C,hd₀,hm₀,by linarith,?_⟩
  intro s M ε d D hd hm
  obtain ⟨H,hS,hP,leaf,top⟩ := inputs D hd hm
  have hM : 1 ≤ M := D.one_le_M
  have hsize : 0 ≤ M*ε := D.size_pos.le
  have hsize₁ : M*ε ≤ 1 := hm.trans hm₁
  obtain ⟨m,hme⟩ : ∃ m, m = M*ε := ⟨_,rfl⟩
  have hcube : C*(M*(M*ε)^2) = C*(M^3*ε^2) := by ring
  rw [← hme] at hS hP leaf top hsize hsize₁ hcube ⊢
  have hq : 0 ≤ m^2 := sq_nonneg m
  have hqM : 0 ≤ M*m^2 := mul_nonneg (zero_le_one.trans hM) hq
  have hqq : m^2 ≤ M*m^2 := le_mul_of_one_le_left hq hM
  have up {a b : ℝ} (hab : a ≤ b) : ENNReal.ofReal a ≤ ENNReal.ofReal b :=
    ENNReal.ofReal_le_ofReal hab
  have src (i : SourceIndex) : D.mixed 2 rE (fun _ : Unit => D.source i) ≤
      ENNReal.ofReal (g*m^2) ∧ ∑ l, D.mixed 2 sE (fun _ : Unit => D.flux i l) ≤
        ENNReal.ofReal (g*(M*m^2)) := by
    rw [hg]
    exact source_products hB hM hsize hsize₁ D.toLocalProduct hS i
  obtain ⟨z₁,-,z₃,z₄,z₅⟩ := prov D.toLocalProduct hsize hsize₁ hM hP
  have hfin := finite_slices D.toFramed z₁
    (fun i => (src i).1.trans_lt ENNReal.ofReal_lt_top) fun i l =>
      ((Finset.single_le_sum (f := fun l => D.mixed 2 sE (fun _ : Unit => D.flux i l))
        (fun _ _ => zero_le) (Finset.mem_univ l)).trans (src i).2).trans_lt ENNReal.ofReal_lt_top
  have hL : D.rotationSize ≤ ENNReal.ofReal (w*(M*m^2)) := by
    rw [hw]
    exact rotationSize_bound D.toLocalProduct hg₀ hM
      (rotationSize_le D.toLocalProduct H hfin) (fun i => (src i).1) fun i => (src i).2
  have hY := temporal_conversion D.toLocalProduct hB₀ hw₀ hZ₀ hM
    ((le_self_add.trans hP.accel).trans (up (mul_le_of_le_one_right hB₀ hsize₁))) hL z₃ z₄ z₅
  refine ⟨fun i => ⟨⟨D.source_smoothOn i,D.flux_smoothOn i⟩,
    Framed.source_spans D.maximal D.vacuum D.coulomb i,fun {t} ht x => ?_,
      (src i).2.trans (up (mul_le_mul_of_nonneg_right c₁ hqM)),
      (src i).1.trans (up (mul_le_mul_of_nonneg_right c₁ hq))⟩,?_,?_,?_,?_,hcube⟩
  · exact (D.laplacian_lap (D.entryW_smooth i) ht x).trans
      (Framed.entry_laplacian D.maximal D.vacuum D.coulomb i ⟨ht,mem_univ x⟩)
  · filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hfin] with t h ht i
    have ht' : t ∈ Icc 0 s := Ioo_subset_Icc_self ht
    obtain ⟨γ,hγ⟩ := H ht'
    exact normalized_entry D.toLocalProduct ht' i hγ (h ht' i)
  · rintro ⟨t,x⟩ hz
    refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by linarith) hq)).mp ?_
    exact (le_iSup (fun x => ENNReal.ofReal (len D.pairs₀ (t,x))) x).trans
      (le_add_self.trans ((leaf t hz.1).trans (up (mul_le_mul_of_nonneg_right (by linarith) hq))))
  · have hC₂ : 0 ≤ C₁*m^2 := mul_nonneg hC₀ hq
    have h₁ : D.mixed ⊤ 4 D.pairs₀ ≤ ENNReal.ofReal (C₁*m^2) :=
      Fields.mixed_top_of_leaf fun t ht => (le_self_add.trans (le_self_add.trans
        (le_self_add.trans le_self_add))).trans (leaf t ht)
    have h₂ : eLpNorm (fun t => D.leafSize t 2 (D.d D.pairs₀) + D.leafSize t 3 (D.d D.pairs₀)) ⊤
        (volume.restrict (Icc 0 s)) ≤ ENNReal.ofReal (C₁*m^2) := by
      rw [eLpNorm_exponent_top,eLpNormEssSup_eq_essSup_enorm]
      refine essSup_le_of_ae_le _ ((ae_restrict_mem measurableSet_Icc).mono fun t ht => ?_)
      refine le_trans ?_ (leaf t ht)
      change D.leafSize t 2 (D.d D.pairs₀) + D.leafSize t 3 (D.d D.pairs₀) ≤ _
      rw [add_assoc (D.leafSize t 4 D.pairs₀)]
      exact le_add_self.trans (le_self_add.trans le_self_add)
    have h₃ : D.mixed ⊤ (3/2) (D.d (D.d D.pairs₀)) ≤ ENNReal.ofReal (C₁*m^2) :=
      Fields.mixed_top_of_leaf fun t ht => (le_add_self.trans le_self_add).trans (leaf t ht)
    refine (add_le_ofReal (add_nonneg hC₂ hC₂) hC₂ (add_le_ofReal hC₂ hC₂ h₁ h₂) h₃).trans (up ?_)
    have := mul_le_mul_of_nonneg_right c₂ hq
    linarith
  · have h₁ : D.mixed 2 ⊤ D.pairs₀ ≤ ENNReal.ofReal (C₁*(M*m^2)) :=
      top.trans (up (mul_le_mul_of_nonneg_left hqq hC₀))
    rw [add_assoc]
    refine (add_le_ofReal (mul_nonneg hC₀ hqM) (mul_nonneg hc₀ hqM) h₁ hY).trans (up ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right c₃ hqM

end Curvature.Connection.Temporal.Improvement
