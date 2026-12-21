import Curvature.Sharp.Resolution.Norms

/-!
# Real block norms and their isometric embeddings

The order-zero real projections are computed before taking
spatial lengths. Their time norms agree with those of the
complex blocks for every exponent, even at infinity.
-/

open Filter MeasureTheory Metric Set FourierTransform
open scoped ENNReal ContDiff Topology Real ComplexConjugate
noncomputable section

namespace Curvature.Sharp

open Sobolev (L2Class Hs weight weight_pos)

open Sobolev (Complexified embedL2)

abbrev RealD (T : ℝ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  Lp (Hs.realSpace (-2) 2 E) 1 (time T)

variable (C : Cutoff) {T r : ℝ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def RealSlabLocalized (T : ℝ) (N j : ℕ) (u : ℝ × X → E) : Prop :=
  AEStronglyMeasurable u (slab T) ∧
  ∀ᵐ t ∂time T, ∃ f : L2Class 2 E, (f : X → E) =ᵐ[volume] (fun x => u (t,x)) ∧ RealLocalized N j f

theorem RealSlabLocalized.complex {N j : ℕ} {u : ℝ × X → E} (h : RealSlabLocalized T N j u) :
    SlabLocalized T N j (fun z => Complexified.embed (u z)) := by
  refine ⟨Complexified.embed.continuous.comp_aestronglyMeasurable h.1,?_⟩
  filter_upwards [h.2] with t ht
  obtain ⟨f,hf,hl⟩ := ht
  exact ⟨embedL2 f,(Sobolev.embedL2_ae f).trans (hf.fun_comp Complexified.embed),hl⟩

omit [FiniteDimensional ℝ E] in
def embedD (T : ℝ) : RealD T E →L[ℝ] D T (Complexified E) :=
  (Hs.realSpace (-2) 2 E).subtypeL.compLpL 1 (time T)

omit [FiniteDimensional ℝ E] in
theorem embedD_ae (h : RealD T E) : ⇑(embedD T h) =ᵐ[time T] fun t => (h t).val :=
  (Hs.realSpace (-2) 2 E).subtypeL.coeFn_compLpL (p := 1) (μ := time T) h

omit [FiniteDimensional ℝ E] in
theorem enorm_embedD (h : RealD T E) : ‖embedD T h‖ₑ = ‖h‖ₑ := by
  rw [Lp.enorm_def,Lp.enorm_def]
  exact eLpNorm_congr_enorm_ae ((embedD_ae h).mono fun _ he => congrArg (‖·‖ₑ) he)

def realSlabBlock (j : ℕ) (T : ℝ) : RealD T E →L[ℝ] Lp (L2Class 2 E) 1 (time T) :=
  (realBlock C j).compLpL 1 (time T)

theorem realSlabBlock_ae (j : ℕ) (h : RealD T E) :
    ⇑(realSlabBlock C j T h) =ᵐ[time T] fun t => realBlock C j (h t) :=
  (realBlock (s := -2) (E := E) C j).coeFn_compLpL (p := 1) (μ := time T) h

theorem realBlock_integrable (j : ℕ) (h : RealD T E) :
    Integrable (fun t => realBlock C j (h t)) (time T) :=
  memLp_one_iff_integrable.mp ((Lp.memLp (realSlabBlock C j T h)).ae_eq (realSlabBlock_ae C j h))

theorem blockSize_embedD (q : ℝ≥0∞) (h : RealD T E) (j : ℕ) :
    blockSize C q (embedD T h) j = eLpNorm (fun t => realBlock C j (h t)) q (time T) := by
  refine eLpNorm_congr_enorm_ae ?_
  filter_upwards [embedD_ae h] with t ht
  rw [ht,enorm_realBlock]

def realBesov (q : ℝ≥0∞) (s : ℝ) (a : ℝ≥0∞) (h : RealD T E) :=
  besov C q s a (embedD T h)
def realP (h : RealD T E) := realBesov C 2 0 1 h
def realB (h : RealD T E) := realBesov C ⊤ 0 1 h
def realSpatialBesov (f : Hs.realSpace r 2 E) := spatialBesov C f.val

theorem realBesov_eq (q : ℝ≥0∞) (s : ℝ) (a : ℝ≥0∞) (h : RealD T E) :
    realBesov C q s a h = eLpNorm (fun j => ENNReal.ofReal (scale j ^ s) *
      eLpNorm (fun t => realBlock C j (h t)) q (time T)) a Measure.count := by
  simp only [realBesov,besov,blockSize_embedD]

theorem realSpatialBesov_eq (f : Hs.realSpace r 2 E) :
    realSpatialBesov C f = ∑' j, ‖realBlock C j f‖ₑ :=
  tsum_congr fun j => (enorm_realBlock C j f).symm

end Curvature.Sharp
