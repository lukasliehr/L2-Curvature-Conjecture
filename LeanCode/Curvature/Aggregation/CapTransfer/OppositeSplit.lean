import Curvature.TransportCap.Splitting

/-!
# The opposing cap of a pair

Step 2 of Lemma `st:fd139-1:test-transport`. The scalar `B₀ = |χ_ν|` is taken at the centre of the
first cap and `M_ω = |Y_ν - Y_ω|` at the angles of the second cap. By the split of the shear
`||χ_ω| - B₀| ≤ 2(K_sh+K)ε + M_ω`, and the centre comparison bounds `M_ω` in `L⁶(dV)`. Hence the
absolute cap of a symbol with `(1+|χ|)|T| ≤ B` or `|T| ≤ (1+|χ|)B` is bounded pointwise by the caps
of `B` and `MB`, also after multiplication by `B₀` in the first case.
-/

open Filter Set MeasureTheory
open scoped ENNReal
noncomputable section

namespace Curvature.Aggregation.CapTransfer

open Angular (Space Sphere σ)
open Optical.AngularGeometry Optical.PhaseSlab
open Tensor (ComplexTensor)
open TransportCap (BorelTensor Cap Localizer Operator SliceFrame Transport length_add_le
  length_nonneg length_smul length_sub_abs length_sub_le tensorLength)

variable {S K Ksh ε : ℝ} {G : Transport S K} {c c' : Cap G}
    {X Y : ℝ × Space → Sphere → Tensor Space 0 2} {p : ℝ × Space} {θ : Sphere} {a : ℤ} {k : ℕ}

section Gap

/-- The scalar `M_ω = |Y_ν - Y_ω|` of the split of the shear. -/
def shearGap (G : Transport S K) (Y : ℝ × Space → Sphere → Tensor Space 0 2) (ν : Sphere)
    (p : ℝ × Space) (θ : Sphere) : ℝ := G.size p (Y p ν - Y p θ,0)

theorem shearGap_nonneg (ν : Sphere) : 0 ≤ shearGap G Y ν p θ := length_nonneg _

theorem shearGap_comm (ν : Sphere) : shearGap G Y ν p θ = shearGap G Y θ p ν := by
  have h : ((Y p ν - Y p θ,0) : ComplexTensor Space 0 2) = (-1:ℝ) • (Y p θ - Y p ν,0) := by
    refine Prod.ext ?_ ?_
    · change Y p ν - Y p θ = (-1:ℝ) • (Y p θ - Y p ν)
      rw [neg_one_smul ℝ (Y p θ - Y p ν),neg_sub]
    · exact (smul_zero _).symm
  rw [shearGap,shearGap,h]
  refine (length_smul _ _).trans ?_
  rw [abs_neg,abs_one,one_mul]
  rfl

/-- The scalar `M_ω` is Borel on the slab and the second cap. -/
theorem shearGap_symbol (h : c.Split ε Ksh X Y) (h' : c'.Split ε Ksh X Y) :
    c'.Symbol (shearGap G Y c.ν) := by
  have h1 : BorelTensor (Time.Domain.closedInterval G.pos) c'.cap
      fun p (_ : Sphere) => ((Y p c.ν,0) : ComplexTensor Space 0 2) :=
    h.borel_Y.section c.center_mem
  refine Eq.mp (congrArg Measurable (funext fun z => ?_)) ((h1.sub h'.borel_Y).length G.slab)
  have h2 : ((Y z.val.1 c.ν,0) - (Y z.val.1 z.val.2,0) : ComplexTensor Space 0 2) =
      (Y z.val.1 c.ν - Y z.val.1 z.val.2,0) := Prod.ext rfl (sub_zero _)
  exact congrArg (tensorLength G.slab z.val.1) h2

/-- The lengths of `χ` at the first centre and at an angle of the second cap. -/
theorem size_compare (h : c.Split ε Ksh X Y) (hF : c.FirstOrder ε) (h' : c'.Split ε Ksh X Y)
    (hF' : c'.FirstOrder ε) (hp : p.1 ∈ Icc 0 S) (hθ : θ ∈ c'.cap) :
    |G.size p (G.chi p c.ν) - G.size p (G.chi p θ)| ≤
      2 * (Ksh + K) * ε + shearGap G Y c.ν p θ := by
  obtain ⟨T,h1,h2⟩ := h.parts hF hp c.center_mem
  obtain ⟨T',h3,h4⟩ := h'.parts hF' hp hθ
  have hd : ((Y p c.ν - Y p θ,0) : ComplexTensor Space 0 2) = (Y p c.ν,0) - (Y p θ,0) :=
    Prod.ext rfl (sub_zero _).symm
  have he : G.chi p c.ν - G.chi p θ = (Y p c.ν - Y p θ,0) + (T - T') := by
    rw [h1,h3,hd]
    abel
  refine (length_sub_abs _ _).trans ?_
  calc G.size p (G.chi p c.ν - G.chi p θ) ≤
        G.size p (Y p c.ν - Y p θ,0) + (G.size p T + G.size p T') := by
        rw [he]
        exact (length_add_le _ _).trans (add_le_add_right (length_sub_le _ _) _)
    _ ≤ _ := by
        rw [shearGap]
        linarith

/-- The centre comparison and the increment of the second cap bound `M_ω` in `L⁶(dV)`. -/
theorem shearGap_norm (h : c.Split ε Ksh X Y) (h' : c'.Split ε Ksh X Y) (hε : 0 ≤ ε)
    (hs : 0 ≤ Ksh) {g : ℝ} (hg : 0 ≤ g)
    (hY : eLpNorm (fun p => G.size p (Y p c.ν - Y p c'.ν,0)) 6 G.V ≤ ENNReal.ofReal g)
    (hθ : θ ∈ c'.cap) : eLpNorm (fun p => shearGap G Y c.ν p θ) 6 G.V ≤
      ENNReal.ofReal (g + Ksh * ε * c'.δ) := by
  have hδ := c'.δ_pos.le
  have m1 : AEMeasurable (fun p => shearGap G Y c.ν p c'.ν) G.V :=
    G.ae_borel ((shearGap_symbol h h').at c'.center_mem)
  have m2 : AEMeasurable (fun p => shearGap G Y c'.ν p θ) G.V :=
    G.ae_borel ((shearGap_symbol h' h').at hθ)
  have h6 : (1:ℝ≥0∞) ≤ 6 := by norm_num
  have h1 : eLpNorm (fun p => shearGap G Y c'.ν p θ) 6 G.V ≤ ENNReal.ofReal (Ksh * ε * c'.δ) := by
    refine (eLpNorm_congr_ae (.of_forall fun p => ?_)).trans_le (h'.increment θ hθ 6 (.inr rfl))
    exact shearGap_comm _
  rw [ENNReal.ofReal_add hg (by positivity)]
  refine (eLpNorm_mono_real fun p => ?_).trans ((eLpNorm_add_le m1.aestronglyMeasurable
    m2.aestronglyMeasurable h6).trans (add_le_add hY h1))
  rw [Real.norm_of_nonneg (shearGap_nonneg _)]
  have h2 : ((Y p c.ν - Y p θ,0) : ComplexTensor Space 0 2) =
      (Y p c.ν - Y p c'.ν,0) + (Y p c'.ν - Y p θ,0) := by
    refine Prod.ext ?_ (add_zero _).symm
    exact (sub_add_sub_cancel _ _ _).symm
  rw [shearGap,h2]
  exact length_add_le _ _

end Gap

section Arrays

variable {W : Type*} [NormedAddCommGroup W]

/-- The absolute cap of a symbol with values in any space is the one of its length. -/
theorem absolute_array (c : Cap G) (e : SliceFrame G.slab) (T : ℝ × Space → Sphere → W)
    (hp : p.1 ∈ Icc 0 S) : (c.capData.operator e).absolute a k T p =
      c.absolute a k (fun p θ => ‖T p θ‖) p := by
  refine lintegral_congr fun θ => ?_
  have h1 : ‖(c.capData.operator e).w p θ‖ₑ = ENNReal.ofReal (G.slab.length p (c.w p θ)) :=
    (ofReal_norm _).symm.trans (congrArg ENNReal.ofReal (e.vector_norm hp _))
  rw [Operator.size,h1,← enorm_norm (T p θ)]
  rfl

/-- A factor which does not depend on the angle comes out of the absolute cap. -/
theorem absolute_factor (c : Cap G) (y : ℝ × Space → ℝ) (F : ℝ × Space → Sphere → ℝ)
    (p : ℝ × Space) :
    c.absolute a k (fun p θ => y p * F p θ) p = ‖y p‖ₑ * c.absolute a k F p := by
  rw [Cap.absolute,Cap.absolute,← lintegral_const_mul' _ _ enorm_ne_top]
  refine lintegral_congr fun θ => ?_
  rw [enorm_mul]
  ring

end Arrays

section Rows

/-- The numerical constant of the two pointwise comparisons. -/
def rowConstant (K Ksh : ℝ) : ℝ := 1 + 2 * (Ksh + K)

variable {t B : ℝ × Space → Sphere → ℝ}

/-- The product `M_ω B`. -/
def gapSymbol (G : Transport S K) (Y : ℝ × Space → Sphere → Tensor Space 0 2) (ν : Sphere)
    (B : ℝ × Space → Sphere → ℝ) (p : ℝ × Space) (θ : Sphere) : ℝ := shearGap G Y ν p θ * B p θ

theorem rowConstant_ge (hK : 0 ≤ K) (hs : 0 ≤ Ksh) : 1 ≤ rowConstant K Ksh := by
  rw [rowConstant]
  linarith

section Real

variable {x y s M b u : ℝ} (hs : 0 ≤ s) (hM : 0 ≤ M)
include hs hM

private theorem weighted_bound (hx : 0 ≤ x) (hu : 0 ≤ u) (h₁ : y ≤ x + (s + M))
    (h₂ : (1 + x) * u ≤ b) : y * u ≤ (1 + s) * (b + M * b) := by
  have h3 : 0 ≤ x * u := mul_nonneg hx hu
  have h4 : u ≤ b := by linarith
  have h5 : x * u ≤ b := by linarith
  have h6 : 0 ≤ M * b := mul_nonneg hM (hu.trans h4)
  have h7 : (s + M) * u ≤ (s + M) * b := mul_le_mul_of_nonneg_left h4 (add_nonneg hs hM)
  have h8 := mul_le_mul_of_nonneg_right h₁ hu
  have h9 := mul_nonneg hs h6
  linarith

private theorem derivative_bound (hy : 0 ≤ y) (hb : 0 ≤ b) (h₁ : x ≤ y + (s + M))
    (h₂ : u ≤ (1 + x) * b) : u ≤ (1 + s) * ((1 + y) * b + M * b) := by
  have h3 := mul_le_mul_of_nonneg_right h₁ hb
  have h4 := mul_nonneg hs (mul_nonneg hy hb)
  have h5 := mul_nonneg hs (mul_nonneg hM hb)
  linarith

end Real

/-- The comparison of the two lengths of `χ` at a size at most one. -/
theorem size_compare_one (h : c.Split ε Ksh X Y) (hF : c.FirstOrder ε) (h' : c'.Split ε Ksh X Y)
    (hF' : c'.FirstOrder ε) (hε' : ε ≤ 1) (hs : 0 ≤ Ksh) (hp : p.1 ∈ Icc 0 S) (hθ : θ ∈ c'.cap) :
    G.size p (G.chi p c.ν) ≤ G.size p (G.chi p θ) + (2 * (Ksh + K) + shearGap G Y c.ν p θ) ∧
    G.size p (G.chi p θ) ≤ G.size p (G.chi p c.ν) + (2 * (Ksh + K) + shearGap G Y c.ν p θ) := by
  have hK : 0 ≤ K := zero_le_one.trans G.one_le
  have h4 := abs_le.mp (size_compare h hF h' hF' hp hθ)
  have h5 : 2 * (Ksh + K) * ε ≤ 2 * (Ksh + K) := mul_le_of_le_one_right (by positivity) hε'
  constructor <;> linarith [h4.1,h4.2]

/-- The symbol `(1+B₀)B`. -/
theorem centre_symbol (c : Cap G) (hB : c'.Symbol B) :
    c'.Symbol fun p θ => (1 + G.size p (G.chi p c.ν)) * B p θ := by
  have h1 : c'.Symbol fun p _ => 1 + G.size p (G.chi p c.ν) :=
    Cap.symbol_const (measurable_const.add (c.symbol_size.at c.center_mem))
  exact Measurable.mul h1 hB

variable (h : c.Split ε Ksh X Y) (hF : c.FirstOrder ε) (h' : c'.Split ε Ksh X Y)
    (hF' : c'.FirstOrder ε) (hε' : ε ≤ 1) (hs : 0 ≤ Ksh) (hB : c'.Symbol B)
    (hp : p.1 ∈ Icc 0 S)
include h hF h' hF' hε' hs hB hp

/-- The rows `d_Pf` and `Zf`, where `(1+|χ|)|T| ≤ B` on the second cap. -/
theorem weighted_row (ht : ∀ θ ∈ c'.cap, (1 + G.size p (G.chi p θ)) * |t p θ| ≤ B p θ) :
    c'.absolute a k t p ≤ c'.absolute a k B p ∧
    ‖G.size p (G.chi p c.ν)‖ₑ * c'.absolute a k t p ≤ ENNReal.ofReal (rowConstant K Ksh) *
      (c'.absolute a k B p + c'.absolute a k (gapSymbol G Y c.ν B) p) := by
  have hK : 0 ≤ K := zero_le_one.trans G.one_le
  have hx (θ : Sphere) : 0 ≤ G.size p (G.chi p θ) := length_nonneg _
  have hb : ∀ θ ∈ c'.cap, |t p θ| ≤ B p θ := by
    intro θ hθ
    have h1 := ht θ hθ
    have h2 := mul_nonneg (hx θ) (abs_nonneg (t p θ))
    linarith
  constructor
  · have h1 := c'.absolute_scale (a := a) (k := k) (F := t) (F' := B) (C := 1) (p := p)
      fun θ hθ => by
        rw [one_mul]
        exact (hb θ hθ).trans (le_abs_self _)
    rwa [ENNReal.ofReal_one,one_mul] at h1
  · refine (absolute_factor c' (fun p => G.size p (G.chi p c.ν)) t p).symm.trans_le ?_
    refine (c'.absolute_scale (F' := fun p θ => B p θ + gapSymbol G Y c.ν B p θ)
      (C := rowConstant K Ksh) fun θ hθ => ?_).trans (mul_le_mul_right (c'.absolute_add hB hp
        fun θ _ => abs_add_le _ _) _)
    have hB0 : 0 ≤ B p θ := (abs_nonneg _).trans (hb θ hθ)
    have hM : 0 ≤ shearGap G Y c.ν p θ := shearGap_nonneg _
    have h9 : 0 ≤ gapSymbol G Y c.ν B p θ := mul_nonneg hM hB0
    rw [abs_mul,abs_of_nonneg (hx c.ν),abs_of_nonneg (add_nonneg hB0 h9)]
    exact weighted_bound (by positivity) hM (hx θ) (abs_nonneg _)
      (size_compare_one h hF h' hF' hε' hs hp hθ).1 (ht θ hθ)

/-- The row `d_P(Lf)`, where `|T| ≤ (1+|χ|)B` on the second cap. -/
theorem derivative_row (hB0 : ∀ θ ∈ c'.cap, 0 ≤ B p θ)
    (ht : ∀ θ ∈ c'.cap, |t p θ| ≤ (1 + G.size p (G.chi p θ)) * B p θ) :
    c'.absolute a k t p ≤ ENNReal.ofReal (rowConstant K Ksh) *
      ((1 + ‖G.size p (G.chi p c.ν)‖ₑ) * c'.absolute a k B p +
        c'.absolute a k (gapSymbol G Y c.ν B) p) := by
  have hK : 0 ≤ K := zero_le_one.trans G.one_le
  have hx (θ : Sphere) : 0 ≤ G.size p (G.chi p θ) := length_nonneg _
  have h7 : c'.absolute a k (fun p θ => (1 + G.size p (G.chi p c.ν)) * B p θ) p ≤
      (1 + ‖G.size p (G.chi p c.ν)‖ₑ) * c'.absolute a k B p := by
    refine (absolute_factor c' (fun p => 1 + G.size p (G.chi p c.ν)) B p).trans_le ?_
    refine mul_le_mul_left ((enorm_add_le _ _).trans_eq ?_) _
    rw [enorm_one]
  refine (c'.absolute_scale (F' := fun p θ => (1 + G.size p (G.chi p c.ν)) * B p θ +
    gapSymbol G Y c.ν B p θ) (C := rowConstant K Ksh) fun θ hθ => ?_).trans
      (mul_le_mul_right ((c'.absolute_add (centre_symbol c hB) hp
        fun θ _ => abs_add_le _ _).trans (add_le_add_left h7 _)) _)
  have hb := hB0 θ hθ
  have hM : 0 ≤ shearGap G Y c.ν p θ := shearGap_nonneg _
  have h9 : 0 ≤ gapSymbol G Y c.ν B p θ := mul_nonneg hM hb
  rw [abs_of_nonneg (add_nonneg (mul_nonneg (add_nonneg zero_le_one (hx c.ν)) hb) h9)]
  exact derivative_bound (by positivity) hM (hx _) hb
    (size_compare_one h hF h' hF' hε' hs hp hθ).2 (ht θ hθ)

end Rows

end Curvature.Aggregation.CapTransfer
