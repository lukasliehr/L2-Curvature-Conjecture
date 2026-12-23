import Curvature.FIO.Face.Majorant
import Mathlib.Analysis.Calculus.ContDiff.Polynomial

/-!
# Pointwise bounds of the differentiated source

For `st:p1-source:derivative`, step 2. The slice gradient of `G_ϖ = Lf + ϖdf` is a combination of
the gradients of `C₀, J_χ, b, d, C₁, τ`. The coefficient `-C₀W(b)d` of `∇τ` is kept apart. All other
terms are bounded by `(1+|χ|)P`, and on the screen `|d||d_Pτ| ≤ P`. This gives one bound for the
full gradient and one for the screen differential, without a second product rule.
-/

open Module Set Polynomial
open scoped ContDiff Topology
noncomputable section

namespace Curvature.FIO.Face

open Angular (Space Sphere)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Buffer (Adapted BufferSlab exists_adapted function_contDiff function_of_contDiff
  ordinaryLength ordinaryLength_nonneg)
open Slab (side)

/-! ### Lengths of slice vectors and of screen differentials -/

section Vectors
variable {J : Time.Domain} {D : NormalSlab J Space Space} {p : ℝ × Space} (hp : p.1 ∈ J.carrier)
include hp

/-- The length of a linear combination of slice vectors. -/
theorem length_combination {ι : Type*} (s : Finset ι) (c : ι → ℝ) (v : ι → Space) :
    D.length p (∑ i ∈ s, c i • v i) ≤ ∑ i ∈ s, |c i| * D.length p (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty,← zero_smul ℝ (0:Space),PhaseSlab.length_smul,abs_zero,
      zero_mul]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    refine (PhaseSlab.length_add_le hp _ _).trans (add_le_add ?_ ih)
    rw [PhaseSlab.length_smul]

/-- If `∇f = R + c∇g`, then `|d_Pf| ≤ |R| + |c||d_Pg|`. -/
theorem screen_split (P : SpherePhase D) (θ : Sphere) {f g : ℝ × Space → ℝ}
    (hf : SmoothFunction J Space f) (hg : SmoothFunction J Space g) {R : Space} {c : ℝ}
    (h : D.grad p f = R + c • D.grad p g) :
    P.size p θ (one (P.gradP θ f p)) ≤
      D.length p R + |c| * P.size p θ (one (P.gradP θ g p)) := by
  have hd {f : ℝ × Space → ℝ} (hf : SmoothFunction J Space f) (v : Space) :
      diff J f p ((0:ℝ),v) = D.slice p (D.grad p f) v :=
    (PhaseSlab.diff_slice hf hp D v).trans (D.grad_pair hp f v).symm
  have h₀ (X : ℝ × Space) : P.proj p θ X = ((0:ℝ),(P.proj p θ X).2) :=
    Prod.ext (Adapted.fst_of hp ((P.laws hp (mem_univ θ)).T_pair X)) rfl
  have e : P.gradP θ f p = (PhaseSlab.observer D p ((0:ℝ),R)).comp (P.proj p θ) +
      c • P.gradP θ g p := by
    refine ContinuousLinearMap.ext fun X => ?_
    change diff J f p (P.proj p θ X) = PhaseSlab.observer D p ((0:ℝ),R) (P.proj p θ X) +
      c * diff J g p (P.proj p θ X)
    rw [h₀ X,hd hf,hd hg,PhaseSlab.observer_slice D hp,h,map_add,map_smul]
    rfl
  rw [e,map_add,map_smul]
  refine (P.size_add _ _).trans ?_
  rw [P.size_smul]
  refine add_le_add ?_ le_rfl
  obtain ⟨b,hb⟩ := exists_adapted hp P θ
  rw [← PhaseSlab.vsize_slice D hp,PhaseSlab.vsize_flat D hp]
  refine le_of_sq_le_sq ?_ (PhaseSlab.size_nonneg D _)
  rw [hb.screen_one hp,hb.one_sq hp,Fin.sum_univ_four]
  change PhaseSlab.observer D p ((0:ℝ),R) (P.proj p θ (b 1)) ^ 2 +
    PhaseSlab.observer D p ((0:ℝ),R) (P.proj p θ (b 2)) ^ 2 ≤ _
  rw [hb.fix_one hp,hb.fix_two hp]
  nlinarith [sq_nonneg (PhaseSlab.observer D p ((0:ℝ),R) (b 0)),
    sq_nonneg (PhaseSlab.observer D p ((0:ℝ),R) (b 3))]

end Vectors

private theorem abs_prod {a b u v : ℝ} (ha : |a| ≤ u) (hb : |b| ≤ v) : |a * b| ≤ u * v := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

section Source
variable {S K : ℝ} (B : BufferSlab S K) (θ : Sphere) (χ₀ : Space → ℝ)

local notation "Jt" => Time.Domain.closedInterval B.pos

/-- The polynomial `V_ϖ = A + sA' - ϖA`. -/
def shiftPoly (A : ℝ[X]) (ϖ : ℝ) : ℝ[X] :=
  A + Polynomial.X * derivative A - Polynomial.C ϖ * A

/-- The shifted source `G_ϖ = Lf + ϖdf` for `f = C₀τA(b)`. -/
def shiftedRate (A : ℝ[X]) (ϖ : ℝ) (q : ℝ × Space) : ℝ :=
  cutTauRate B θ χ₀ A q + ϖ * ((B.phase.jet q θ).d * cutTau B θ χ₀ A q)

variable {B θ χ₀} (hχ : ContDiff ℝ ∞ χ₀)

private theorem poly_smooth (A : ℝ[X]) :
    ContDiffOn ℝ ∞ (fun q => A.eval (B.phase.b q θ)) (side (Jt).carrier Space) := by
  have h := (A.contDiff_aeval (𝕜 := ℝ) ∞).comp_contDiffOn
    (function_contDiff (lapse_smooth (B := B) (θ := θ)))
  exact h.congr fun q _ => (congrFun (Polynomial.coe_aeval_eq_eval (B.phase.b q θ)) A).symm

include hχ

theorem cutTau_smooth (A : ℝ[X]) : SmoothFunction Jt Space (cutTau B θ χ₀ A) :=
  function_of_contDiff (((function_contDiff (cutoff₀_smooth (B := B) hχ)).mul
    (function_contDiff (expansion_smooth (B := B) (θ := θ)))).mul (poly_smooth A))

theorem source_smooth (A W : ℝ[X]) : SmoothFunction Jt Space (source B θ χ₀ A W) := by
  have h₀ := function_contDiff (cutoff₀_smooth (B := B) hχ)
  have h₁ := function_contDiff (cutoff₁_smooth (B := B) (θ := θ) hχ)
  have hJ := function_contDiff (shearSquare_smooth (B := B) (θ := θ))
  have hd := function_contDiff (nonaffinity_smooth (B := B) (θ := θ))
  have hτ := function_contDiff (expansion_smooth (B := B) (θ := θ))
  exact function_of_contDiff ((((h₀.mul (poly_smooth A)).mul hJ).neg.sub
    (((h₀.mul (poly_smooth W)).mul hd).mul hτ)).add ((h₁.mul (poly_smooth A)).mul hτ))

theorem shiftedRate_eq (A : ℝ[X]) (ϖ : ℝ) {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S) :
    shiftedRate B θ χ₀ A ϖ p = source B θ χ₀ A (shiftPoly A ϖ) p := cutTau_rate hχ hp A ϖ

theorem shiftedRate_smooth (A : ℝ[X]) (ϖ : ℝ) :
    SmoothFunction Jt Space (shiftedRate B θ χ₀ A ϖ) :=
  function_of_contDiff ((function_contDiff (source_smooth hχ A (shiftPoly A ϖ))).congr
    fun _ hq => shiftedRate_eq hχ A ϖ hq.1)

variable {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S)
include hp

/-- The slice gradient of the density `f = C₀τA(b)`. -/
theorem cutTau_gradient (A : ℝ[X]) : B.slab.grad p (cutTau B θ χ₀ A) =
    ((PhaseSlab.tau B.phase p θ * A.eval (B.phase.b p θ)) • B.slab.grad p (cutoff₀ χ₀) +
      (cutoff₀ χ₀ p * PhaseSlab.tau B.phase p θ * (derivative A).eval (B.phase.b p θ)) •
        B.slab.grad p fun q => B.phase.b q θ) +
      (cutoff₀ χ₀ p * A.eval (B.phase.b p θ)) •
        B.slab.grad p fun q => PhaseSlab.tau B.phase q θ := by
  have h₀ := slice_derivative (cutoff₀_smooth (B := B) hχ) hp
  have hτ := slice_derivative (expansion_smooth (B := B) (θ := θ)) hp
  have hb := slice_derivative (lapse_smooth (B := B) (θ := θ)) hp
  have hA := (A.hasDerivAt (B.phase.b p θ)).comp_hasFDerivAt p.2 hb
  refine (grad_of_slice (D := B.slab) (f := cutTau B θ χ₀ A) ((h₀.mul hτ).mul hA)).trans ?_
  simp only [PhaseSlab.grad_eq,map_add,map_smul,Pi.mul_apply,Prod.mk.eta]
  module

omit hp in
/-- The part of the gradient of the source without the term `-C₀W(b)d∇τ`. -/
theorem source_gradient_split (A W : ℝ[X]) (hp : p.1 ∈ Icc 0 S) :
    B.slab.grad p (source B θ χ₀ A W) = ∑ i : Fin 6,
      (![-(A.eval (B.phase.b p θ) * shearSquare B θ p) -
            W.eval (B.phase.b p θ) * (B.phase.jet p θ).d * PhaseSlab.tau B.phase p θ,
          -(cutoff₀ χ₀ p * A.eval (B.phase.b p θ)),
          -(cutoff₀ χ₀ p * (derivative A).eval (B.phase.b p θ) * shearSquare B θ p) -
            cutoff₀ χ₀ p * (derivative W).eval (B.phase.b p θ) * (B.phase.jet p θ).d *
              PhaseSlab.tau B.phase p θ +
            cutoff₁ B θ χ₀ p * (derivative A).eval (B.phase.b p θ) * PhaseSlab.tau B.phase p θ,
          -(cutoff₀ χ₀ p * W.eval (B.phase.b p θ) * PhaseSlab.tau B.phase p θ),
          A.eval (B.phase.b p θ) * PhaseSlab.tau B.phase p θ,
          cutoff₁ B θ χ₀ p * A.eval (B.phase.b p θ)] i : ℝ) •
        (![B.slab.grad p (cutoff₀ χ₀),B.slab.grad p (shearSquare B θ),
          B.slab.grad p (fun q => B.phase.b q θ),B.slab.grad p (fun q => (B.phase.jet q θ).d),
          B.slab.grad p (cutoff₁ B θ χ₀),
          B.slab.grad p (fun q => PhaseSlab.tau B.phase q θ)] i : Space) +
      (-(cutoff₀ χ₀ p * W.eval (B.phase.b p θ) * (B.phase.jet p θ).d)) •
        B.slab.grad p fun q => PhaseSlab.tau B.phase q θ := by
  rw [source_gradient hχ hp A W,Fin.sum_univ_six]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  module

/-! ### The bounds at a point -/

/-- The bounds used at a point of the slab. The polynomials `A`, `V_ϖ` and their derivatives are at
most `m` at `b`, the trace is at most `k`, and the cutoff coefficients `C₀, C₁` with their gradients
are at most `c`. -/
structure PointBounds (B : BufferSlab S K) (θ : Sphere) (χ₀ : Space → ℝ) (p : ℝ × Space)
    (A W : ℝ[X]) (m k c : ℝ) : Prop where
  slab : p.1 ∈ Icc 0 S
  one_le : 1 ≤ k
  value : |A.eval (B.phase.b p θ)| ≤ m
  slope : |(derivative A).eval (B.phase.b p θ)| ≤ m
  value' : |W.eval (B.phase.b p θ)| ≤ m
  slope' : |(derivative W).eval (B.phase.b p θ)| ≤ m
  trace : |PhaseSlab.tau B.phase p θ| ≤ k
  cut₀ : |cutoff₀ χ₀ p| + B.slab.length p (B.slab.grad p (cutoff₀ χ₀)) ≤ c
  cut₁ : |cutoff₁ B θ χ₀ p| + B.slab.length p (B.slab.grad p (cutoff₁ B θ χ₀)) ≤ c

omit hχ in
/-- `|∇b| ≤ W`. -/
theorem gradb_le : B.slab.length p (B.slab.grad p fun q => B.phase.b q θ) ≤ raySum B θ p := by
  have h := Buffer.gradient_le B.phase θ hp (lapse_smooth (B := B) (θ := θ))
  have h₁ : raySum B θ p = ordinaryLength B.phase θ .dPb p + ordinaryLength B.phase θ .Lb p +
      ordinaryLength B.phase θ .Bb p + ordinaryLength B.phase θ .dPtau p := by
    rw [raySum,Fin.sum_univ_four]
    rfl
  have h₂ := ordinaryLength_nonneg B.phase θ .Lb p
  have h₃ := ordinaryLength_nonneg B.phase θ .Bb p
  have h₄ := ordinaryLength_nonneg B.phase θ .dPtau p
  have h₅ : B.slab.length p (B.slab.grad p fun q => B.phase.b q θ) ≤
      ordinaryLength B.phase θ .dPb p +
        (ordinaryLength B.phase θ .Lb p + ordinaryLength B.phase θ .Bb p) / 2 := h
  linarith

omit hχ hp in
/-- `|d_Pτ| ≤ W`. -/
theorem dPtau_le (p : ℝ × Space) : ordinaryLength B.phase θ .dPtau p ≤ raySum B θ p :=
  Finset.single_le_sum (f := fun i => ordinaryLength B.phase θ (rayTerm i) p)
    (fun i _ => ordinaryLength_nonneg B.phase θ (rayTerm i) p) (Finset.mem_univ (3 : Fin 4))

section Estimates
omit hp
variable {A W : ℝ[X]} {m k c : ℝ} (h : PointBounds B θ χ₀ p A W m k c)
include h

omit hχ in
theorem PointBounds.nonneg : 0 ≤ m ∧ 0 ≤ k ∧ 0 ≤ c :=
  ⟨(abs_nonneg _).trans h.value,zero_le_one.trans h.one_le,
    (add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)).trans h.cut₀⟩

omit hχ in
theorem PointBounds.cuts : |cutoff₀ χ₀ p| ≤ c ∧
    B.slab.length p (B.slab.grad p (cutoff₀ χ₀)) ≤ c ∧ |cutoff₁ B θ χ₀ p| ≤ c ∧
      B.slab.length p (B.slab.grad p (cutoff₁ B θ χ₀)) ≤ c := by
  have h₀ : 0 ≤ B.slab.length p (B.slab.grad p (cutoff₀ χ₀)) := Real.sqrt_nonneg _
  have h₁ : 0 ≤ B.slab.length p (B.slab.grad p (cutoff₁ B θ χ₀)) := Real.sqrt_nonneg _
  refine ⟨?_,?_,?_,?_⟩ <;> linarith [h.cut₀,h.cut₁,abs_nonneg (cutoff₀ χ₀ p),
    abs_nonneg (cutoff₁ B θ χ₀ p)]

/-- `(1+|χ|)|d_Pf| ≤ 3kcm P`. -/
theorem PointBounds.screen_density : (1 + ordinaryLength B.phase θ .chi p) *
    B.phase.size p θ (one (B.phase.gradP θ (cutTau B θ χ₀ A) p)) ≤
      3 * k * (c * m) * majorant B θ p := by
  obtain ⟨hm,hk,hc⟩ := h.nonneg
  obtain ⟨a₀,a₁,-,-⟩ := h.cuts
  have hp := h.slab
  have hn (m) : 0 ≤ ordinaryLength B.phase θ m p := ordinaryLength_nonneg B.phase θ m p
  have ht : |PhaseSlab.tau B.phase p θ| ≤ 2 * ordinaryLength B.phase θ .chi p :=
    Buffer.tau_le B.phase θ hp
  have h₁ := screen_split hp B.phase θ (cutTau_smooth hχ A) (expansion_smooth (B := B) (θ := θ))
    (cutTau_gradient hχ hp A)
  have h₂ := (PhaseSlab.length_add_le (D := B.slab) hp
    ((PhaseSlab.tau B.phase p θ * A.eval (B.phase.b p θ)) • B.slab.grad p (cutoff₀ χ₀))
      ((cutoff₀ χ₀ p * PhaseSlab.tau B.phase p θ * (derivative A).eval (B.phase.b p θ)) •
        B.slab.grad p fun q => B.phase.b q θ))
  rw [PhaseSlab.length_smul,PhaseSlab.length_smul] at h₂
  set x := ordinaryLength B.phase θ .chi p with hx
  set w := raySum B θ p with hw
  set t := |PhaseSlab.tau B.phase p θ| with htd
  have hx₀ : 0 ≤ x := hn .chi
  have hw₀ : 0 ≤ w := raySum_nonneg B θ p
  have ht₀ : 0 ≤ t := abs_nonneg _
  have b₁ : |PhaseSlab.tau B.phase p θ * A.eval (B.phase.b p θ)| *
      B.slab.length p (B.slab.grad p (cutoff₀ χ₀)) ≤ t * m * c :=
    mul_le_mul (abs_prod le_rfl h.value) a₁ (Real.sqrt_nonneg _) (by positivity)
  have b₂ : |cutoff₀ χ₀ p * PhaseSlab.tau B.phase p θ * (derivative A).eval (B.phase.b p θ)| *
      B.slab.length p (B.slab.grad p fun q => B.phase.b q θ) ≤ c * t * m * w :=
    mul_le_mul (abs_prod (abs_prod a₀ le_rfl) h.slope) (gradb_le hp) (Real.sqrt_nonneg _)
      (by positivity)
  have b₃ : |cutoff₀ χ₀ p * A.eval (B.phase.b p θ)| *
      B.phase.size p θ (one (B.phase.gradP θ (fun q => PhaseSlab.tau B.phase q θ) p)) ≤
        c * m * w :=
    mul_le_mul (abs_prod a₀ h.value) (dPtau_le (B := B) (θ := θ) p) (B.phase.size_nonneg _)
      (by positivity)
  have b₄ : B.phase.size p θ (one (B.phase.gradP θ (cutTau B θ χ₀ A) p)) ≤
      c * m * (t + t * w + w) := by
    refine (h₁.trans (add_le_add (h₂.trans (add_le_add b₁ b₂)) b₃)).trans (le_of_eq ?_)
    ring
  have b₅ : (1 + x) * (t + t * w + w) ≤ 3 * k * majorant B θ p := by
    have e₁ : (1 + x) * t ≤ 2 * x + x * k := by nlinarith [h.trace]
    have e₂ : (1 + x) * (t * w) ≤ (1 + x) * (k * w) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h.trace hw₀) (by positivity)
    obtain ⟨l,hl,rfl⟩ : ∃ l, 0 ≤ l ∧ k = 1 + l := ⟨k - 1,sub_nonneg.mpr h.one_le,by ring⟩
    have hy := hn .d
    have hg := gradChiLength_nonneg B θ p
    have he := gradDLength_nonneg B θ p
    have hz := hn .gradtau
    refine le_trans (b := (2 * x + x * (1 + l)) + (1 + x) * ((1 + l) * w) + (1 + x) * w) ?_ ?_
    · nlinarith
    · rw [majorant,← hx,← hw,← sub_nonneg]
      ring_nf
      positivity
  calc _ ≤ (1 + x) * (c * m * (t + t * w + w)) := mul_le_mul_of_nonneg_left b₄ (by positivity)
    _ = c * m * ((1 + x) * (t + t * w + w)) := by ring
    _ ≤ c * m * (3 * k * majorant B θ p) := mul_le_mul_of_nonneg_left b₅ (by positivity)
    _ = _ := by ring

omit hχ in
/-- The remainder of the gradient of the source, without the term `-C₀W(b)d∇τ`. -/
theorem PointBounds.remainder : ∑ i : Fin 6,
      |(![-(A.eval (B.phase.b p θ) * shearSquare B θ p) -
            W.eval (B.phase.b p θ) * (B.phase.jet p θ).d * PhaseSlab.tau B.phase p θ,
          -(cutoff₀ χ₀ p * A.eval (B.phase.b p θ)),
          -(cutoff₀ χ₀ p * (derivative A).eval (B.phase.b p θ) * shearSquare B θ p) -
            cutoff₀ χ₀ p * (derivative W).eval (B.phase.b p θ) * (B.phase.jet p θ).d *
              PhaseSlab.tau B.phase p θ +
            cutoff₁ B θ χ₀ p * (derivative A).eval (B.phase.b p θ) * PhaseSlab.tau B.phase p θ,
          -(cutoff₀ χ₀ p * W.eval (B.phase.b p θ) * PhaseSlab.tau B.phase p θ),
          A.eval (B.phase.b p θ) * PhaseSlab.tau B.phase p θ,
          cutoff₁ B θ χ₀ p * A.eval (B.phase.b p θ)] i : ℝ)| * B.slab.length p
        (![B.slab.grad p (cutoff₀ χ₀),B.slab.grad p (shearSquare B θ),
          B.slab.grad p (fun q => B.phase.b q θ),B.slab.grad p (fun q => (B.phase.jet q θ).d),
          B.slab.grad p (cutoff₁ B θ χ₀),
          B.slab.grad p (fun q => PhaseSlab.tau B.phase q θ)] i : Space) +
      c * m * (ordinaryLength B.phase θ .d p * raySum B θ p) ≤
    2 * k * (c * m) * ((1 + ordinaryLength B.phase θ .chi p) * majorant B θ p) := by
  obtain ⟨hm,hk,hc⟩ := h.nonneg
  obtain ⟨a₀,a₁,a₂,a₃⟩ := h.cuts
  have hp := h.slab
  have hn (m) : 0 ≤ ordinaryLength B.phase θ m p := ordinaryLength_nonneg B.phase θ m p
  have ht : |PhaseSlab.tau B.phase p θ| ≤ 2 * ordinaryLength B.phase θ .chi p :=
    Buffer.tau_le B.phase θ hp
  have hJ : |shearSquare B θ p| ≤ ordinaryLength B.phase θ .chi p ^ 2 := by
    rw [shearSquare_eq hp,abs_of_nonneg (sq_nonneg _)]
  have hG := shearSquare_gradient (B := B) (θ := θ) hp
  have hd : |(B.phase.jet p θ).d| ≤ ordinaryLength B.phase θ .d p := le_rfl
  have hb := gradb_le (B := B) (θ := θ) hp
  have hx₀ := hn .chi
  have hy₀ := hn .d
  have hw₀ := raySum_nonneg B θ p
  have hg₀ := gradChiLength_nonneg B θ p
  have he₀ := gradDLength_nonneg B θ p
  have hz₀ := hn .gradtau
  rw [Fin.sum_univ_six]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  change _ + _ + _ + |-(cutoff₀ χ₀ p * W.eval (B.phase.b p θ) * PhaseSlab.tau B.phase p θ)| *
    gradDLength B θ p + _ + |cutoff₁ B θ χ₀ p * A.eval (B.phase.b p θ)| *
      ordinaryLength B.phase θ .gradtau p + _ ≤ _
  set x := ordinaryLength B.phase θ .chi p with hx
  set y := ordinaryLength B.phase θ .d p with hy
  set z := ordinaryLength B.phase θ .gradtau p with hz
  set w := raySum B θ p with hw
  set g := gradChiLength B θ p with hg
  set e := gradDLength B θ p with he
  have b₁ : |-(A.eval (B.phase.b p θ) * shearSquare B θ p) -
      W.eval (B.phase.b p θ) * (B.phase.jet p θ).d * PhaseSlab.tau B.phase p θ| *
        B.slab.length p (B.slab.grad p (cutoff₀ χ₀)) ≤ (m * x ^ 2 + m * y * k) * c := by
    refine mul_le_mul ((abs_sub _ _).trans (add_le_add ?_ ?_)) a₁ (Real.sqrt_nonneg _)
      (by positivity)
    · rw [abs_neg]
      exact abs_prod h.value hJ
    · exact abs_prod (abs_prod h.value' hd) h.trace
  have b₂ : |-(cutoff₀ χ₀ p * A.eval (B.phase.b p θ))| *
      B.slab.length p (B.slab.grad p (shearSquare B θ)) ≤ c * m * (2 * x * g) := by
    rw [abs_neg]
    exact mul_le_mul (abs_prod a₀ h.value) hG (Real.sqrt_nonneg _) (by positivity)
  have b₃ : |-(cutoff₀ χ₀ p * (derivative A).eval (B.phase.b p θ) * shearSquare B θ p) -
      cutoff₀ χ₀ p * (derivative W).eval (B.phase.b p θ) * (B.phase.jet p θ).d *
        PhaseSlab.tau B.phase p θ +
      cutoff₁ B θ χ₀ p * (derivative A).eval (B.phase.b p θ) * PhaseSlab.tau B.phase p θ| *
        B.slab.length p (B.slab.grad p fun q => B.phase.b q θ) ≤
      (c * m * x ^ 2 + c * m * y * k + c * m * k) * w := by
    refine mul_le_mul ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans
      (add_le_add ?_ ?_)) ?_)) hb (Real.sqrt_nonneg _) (by positivity)
    · rw [abs_neg]
      exact abs_prod (abs_prod a₀ h.slope) hJ
    · exact abs_prod (abs_prod (abs_prod a₀ h.slope') hd) h.trace
    · exact abs_prod (abs_prod a₂ h.slope) h.trace
  have b₄ : |-(cutoff₀ χ₀ p * W.eval (B.phase.b p θ) * PhaseSlab.tau B.phase p θ)| * e ≤
      c * m * k * e := by
    rw [abs_neg]
    exact mul_le_mul_of_nonneg_right (abs_prod (abs_prod a₀ h.value') h.trace) he₀
  have b₅ : |A.eval (B.phase.b p θ) * PhaseSlab.tau B.phase p θ| *
      B.slab.length p (B.slab.grad p (cutoff₁ B θ χ₀)) ≤ m * (2 * x) * c :=
    mul_le_mul (abs_prod h.value ht) a₃ (Real.sqrt_nonneg _) (by positivity)
  have b₆ : |cutoff₁ B θ χ₀ p * A.eval (B.phase.b p θ)| * z ≤ c * m * z :=
    mul_le_mul_of_nonneg_right (abs_prod a₂ h.value) hz₀
  have b₇ : x ^ 2 + y * k + 2 * x * g + (x ^ 2 + y * k + k) * w + k * e + 2 * x + z + y * w ≤
      2 * k * ((1 + x) * majorant B θ p) := by
    obtain ⟨l,hl,rfl⟩ : ∃ l, 0 ≤ l ∧ k = 1 + l := ⟨k - 1,sub_nonneg.mpr h.one_le,by ring⟩
    rw [majorant,← hx,← hy,← hz,← hw,← hg,← he,← sub_nonneg]
    ring_nf
    positivity
  refine (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add b₁ b₂) b₃) b₄)
    b₅) b₆) le_rfl).trans ?_
  calc _ = c * m * (x ^ 2 + y * k + 2 * x * g + (x ^ 2 + y * k + k) * w + k * e + 2 * x + z +
        y * w) := by ring
    _ ≤ c * m * (2 * k * ((1 + x) * majorant B θ p)) :=
      mul_le_mul_of_nonneg_left b₇ (by positivity)
    _ = _ := by ring

end Estimates

section Rates
omit hp
variable {A : ℝ[X]} {ϖ m k c : ℝ} (h : PointBounds B θ χ₀ p A (shiftPoly A ϖ) m k c)
include h

/-- `|d_PG_ϖ| ≤ 2kcm (1+|χ|)P`. -/
theorem PointBounds.screen_rate :
    B.phase.size p θ (one (B.phase.gradP θ (shiftedRate B θ χ₀ A ϖ) p)) ≤
      2 * k * (c * m) * ((1 + ordinaryLength B.phase θ .chi p) * majorant B θ p) := by
  obtain ⟨hm,hk,hc⟩ := h.nonneg
  have hp := h.slab
  have hs : B.slab.grad p (shiftedRate B θ χ₀ A ϖ) =
      B.slab.grad p (source B θ χ₀ A (shiftPoly A ϖ)) := cutTau_rate_gradient hχ A ϖ hp
  have h₁ := screen_split hp B.phase θ (shiftedRate_smooth hχ A ϖ)
    (expansion_smooth (B := B) (θ := θ)) (hs.trans (source_gradient_split hχ A _ hp))
  refine h₁.trans ((add_le_add (length_combination (D := B.slab) hp _ _ _) ?_).trans
    h.remainder)
  rw [abs_neg]
  have h₂ : |cutoff₀ χ₀ p * (shiftPoly A ϖ).eval (B.phase.b p θ) * (B.phase.jet p θ).d| ≤
      c * m * ordinaryLength B.phase θ .d p :=
    abs_prod (abs_prod h.cuts.1 h.value') le_rfl
  refine (mul_le_mul h₂ (dPtau_le (B := B) (θ := θ) p) (B.phase.size_nonneg _)
    (mul_nonneg (mul_nonneg hc hm) (ordinaryLength_nonneg _ _ _ _))).trans (le_of_eq ?_)
  ring

/-- `|∇G_ϖ| ≤ 2kcm (1+|χ|)P + cm |d||∇τ|`. -/
theorem PointBounds.gradient_rate :
    B.slab.length p (B.slab.grad p (shiftedRate B θ χ₀ A ϖ)) ≤
      2 * k * (c * m) * ((1 + ordinaryLength B.phase θ .chi p) * majorant B θ p) +
        c * m * (ordinaryLength B.phase θ .d p * ordinaryLength B.phase θ .gradtau p) := by
  obtain ⟨hm,hk,hc⟩ := h.nonneg
  have hp := h.slab
  have hs : B.slab.grad p (shiftedRate B θ χ₀ A ϖ) =
      B.slab.grad p (source B θ χ₀ A (shiftPoly A ϖ)) := cutTau_rate_gradient hχ A ϖ hp
  have h₀ : 0 ≤ c * m * (ordinaryLength B.phase θ .d p * raySum B θ p) :=
    mul_nonneg (mul_nonneg hc hm)
      (mul_nonneg (ordinaryLength_nonneg _ _ _ _) (raySum_nonneg B θ p))
  rw [hs,source_gradient_split hχ A _ hp]
  refine (PhaseSlab.length_add_le (D := B.slab) hp _ _).trans (add_le_add
    ((length_combination (D := B.slab) hp _ _ _).trans
      ((le_add_of_nonneg_right h₀).trans h.remainder)) ?_)
  rw [PhaseSlab.length_smul,abs_neg]
  have h₂ : |cutoff₀ χ₀ p * (shiftPoly A ϖ).eval (B.phase.b p θ) * (B.phase.jet p θ).d| ≤
      c * m * ordinaryLength B.phase θ .d p :=
    abs_prod (abs_prod h.cuts.1 h.value') le_rfl
  refine (mul_le_mul_of_nonneg_right h₂ (Real.sqrt_nonneg _)).trans (le_of_eq ?_)
  change _ * ordinaryLength B.phase θ .gradtau p = _
  ring

/-- `|G_ϖ| ≤ cm (|χ|²+|d||τ|+|τ|)`. -/
theorem PointBounds.abs_rate : |shiftedRate B θ χ₀ A ϖ p| ≤
    c * m * (ordinaryLength B.phase θ .chi p ^ 2 +
      ordinaryLength B.phase θ .d p * |PhaseSlab.tau B.phase p θ| +
        |PhaseSlab.tau B.phase p θ|) := by
  obtain ⟨hm,hk,hc⟩ := h.nonneg
  obtain ⟨a₀,-,a₂,-⟩ := h.cuts
  have hp := h.slab
  have hJ : |shearSquare B θ p| ≤ ordinaryLength B.phase θ .chi p ^ 2 := by
    rw [shearSquare_eq hp,abs_of_nonneg (sq_nonneg _)]
  have hd : |(B.phase.jet p θ).d| ≤ ordinaryLength B.phase θ .d p := le_rfl
  rw [shiftedRate_eq hχ A ϖ hp,source]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add
    ((abs_neg _).trans_le (abs_prod (abs_prod a₀ h.value) hJ))
    (abs_prod (abs_prod (abs_prod a₀ h.value') hd) le_rfl)))
      (abs_prod (abs_prod a₂ h.value) le_rfl)).trans (le_of_eq ?_))
  ring

end Rates

end Source
end Curvature.FIO.Face
