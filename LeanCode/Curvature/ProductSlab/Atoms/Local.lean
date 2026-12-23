import Curvature.ProductSlab.Atoms.Data

/-!
# The local derivative maps of the atom data

The maps of Definition `st:fm163-1:atom-data` on arbitrary compact sets B of the closed slab, in
particular on compact cylinders `J × Q`. Restriction is contractive and the core is dense, so there
is exactly one bounded extension of the core derivatives on each B, and the extensions are
compatible. The classes on the increasing cylinders are pasted to functions on the closed slab,
which are the fields `dPh` and `d²Ph`.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Topology

noncomputable section

namespace Curvature.ProductSlab.FixedPhase

open Angular (Space)
open Impulse (SmoothPair changeL change_mem change_bound)
open Wave (Point)
open Wave.Normal

section Cylinders

variable {S : ℝ}

theorem cylinder_strip (L : ℝ) : Impulse.cylinder S L ⊆ strip 0 S :=
  prod_mono Subset.rfl (subset_univ _)

theorem cylinder_mono {L L' : ℝ} (h : L ≤ L') : Impulse.cylinder S L ⊆ Impulse.cylinder S L' :=
  prod_mono Subset.rfl fun _ hx i => (hx i).trans h

theorem mem_cylinder {p : Point 3} (hp : p ∈ strip 0 S) {L : ℝ} (hL : ‖p.2‖ ≤ L) :
    p ∈ Impulse.cylinder S L :=
  ⟨hp.1,fun i => (Real.norm_eq_abs _).symm.le.trans ((PiLp.norm_apply_le p.2 i).trans hL)⟩

/-- Compact subsets of the closed slab are contained in a cylinder. -/
theorem exists_cylinder {B : Set (Point 3)} (hB : IsCompact B) (hs : B ⊆ strip 0 S) :
    ∃ L, B ⊆ Impulse.cylinder S L := by
  obtain ⟨L,hL⟩ := (hB.image continuous_snd).isBounded.subset_closedBall 0
  exact ⟨L,fun p hp => mem_cylinder (hs hp) (mem_closedBall_zero_iff.mp (hL ⟨p,hp,rfl⟩))⟩

/-- Cylinders over one time have zero volume. -/
theorem volume_time (t : ℝ) (Q : Set Space) : volume (({t} : Set ℝ) ×ˢ Q) = 0 := by
  rw [Measure.volume_eq_prod,Measure.prod_prod,Real.volume_singleton,zero_mul]

end Cylinders

namespace Product

variable {S : ℝ} (P : Product S) {B B' : Set (Point 3)}

/-- Restriction of square integrable classes to a smaller set. -/
def narrow (h : B ⊆ B') : Lp ℂ 2 (P.volumeOn B') →L[ℝ] Lp ℂ 2 (P.volumeOn B) :=
  (changeL (C := 1) (by rw [ENNReal.ofReal_one,one_smul]; exact P.volumeOn_mono h)
    zero_le_one).restrictScalars ℝ

theorem narrow_ae (h : B ⊆ B') (F : Lp ℂ 2 (P.volumeOn B')) :
    P.narrow h F =ᵐ[P.volumeOn B] F :=
  (change_mem (C := 1) (by rw [ENNReal.ofReal_one,one_smul]; exact P.volumeOn_mono h) F).coeFn_toLp

/-- Restriction is contractive. -/
theorem norm_narrow_le (h : B ⊆ B') (F : Lp ℂ 2 (P.volumeOn B')) : ‖P.narrow h F‖ ≤ ‖F‖ := by
  have := change_bound (C := 1) (μ := P.volumeOn B') (μ' := P.volumeOn B)
    (by rw [ENNReal.ofReal_one,one_smul]; exact P.volumeOn_mono h) zero_le_one F
  rwa [Real.sqrt_one,one_mul] at this

/-- On a set of zero volume there is only the zero class. -/
theorem class_zero (h : volume B = 0) (F : Lp ℂ 2 (P.volumeOn B)) : F = 0 :=
  Lp.ext (Eventually.filter_mono (ae_eq_bot.mpr (P.volumeOn_null h)).le eventually_bot)

/-- An almost everywhere statement on all cylinders holds almost everywhere on the slab. -/
theorem ae_vol {Q : Point 3 → Prop}
    (h : ∀ n : ℕ, ∀ᵐ p ∂P.volumeOn (Impulse.cylinder S n), Q p) : ∀ᵐ p ∂P.vol, Q p := by
  have h' (n : ℕ) : ∀ᵐ p ∂P.vol, p ∈ Impulse.cylinder S n → Q p := by
    refine (ae_restrict_iff' (Impulse.cylinder_measurable S n)).mp ?_
    rw [P.volumeOn_restrict (cylinder_strip _)]
    exact h n
  filter_upwards [ae_all_iff.mpr h',
    (P.volumeOn_ac _).ae_le (ae_restrict_mem (strip_measurable S))] with p hp hs
  exact hp ⌈‖p.2‖⌉₊ (mem_cylinder hs (Nat.le_ceil _))

/-- The function on the slab which is pasted from classes on the cylinders. -/
def paste (T : ∀ L : ℝ, Lp ℂ 2 (P.volumeOn (Impulse.cylinder S L))) (p : Point 3) : ℂ :=
  T (⌈‖p.2‖⌉₊ : ℕ) p

theorem paste_ae {T : ∀ L : ℝ, Lp ℂ 2 (P.volumeOn (Impulse.cylinder S L))}
    (hT : ∀ {L L' : ℝ}, L ≤ L' → T L' =ᵐ[P.volumeOn (Impulse.cylinder S L)] T L) (L : ℝ) :
    P.paste T =ᵐ[P.volumeOn (Impulse.cylinder S L)] T L := by
  have h (n : ℕ) : ∀ᵐ p ∂P.volumeOn (Impulse.cylinder S L), p ∈ Impulse.cylinder S n →
      T n p = T L p := by
    rcases le_total (n:ℝ) L with hn | hn
    · have h₁ : ∀ᵐ p ∂(P.volumeOn (Impulse.cylinder S L)).restrict (Impulse.cylinder S n),
          T n p = T L p := by
        rw [P.volumeOn_restrict (cylinder_mono hn)]
        exact (hT hn).symm
      exact (ae_restrict_iff' (Impulse.cylinder_measurable S n)).mp h₁
    · filter_upwards [hT hn] with p hp _ using hp
  filter_upwards [ae_all_iff.mpr h,
    (P.volumeOn_ac _).ae_le (ae_restrict_mem (Impulse.cylinder_measurable S L))] with p hp hq
  exact hp ⌈‖p.2‖⌉₊ (mem_cylinder (cylinder_strip L hq) (Nat.le_ceil _))

end Product

namespace AtomData

variable {S K : ℝ} {P : Product S} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [SeparableSpace X] (D : AtomData P K X) {B B' : Set (Point 3)}

/-- Bounded maps are determined by their values on the core. -/
theorem ext_core {T T' : X →L[ℝ] Lp ℂ 2 (P.volumeOn B)} (v : (Space → ℂ × ℂ) → Point 3 → ℂ)
    (h : ∀ h f, SmoothPair f → D.spectral h =ᵐ[volume] f → T h =ᵐ[P.volumeOn B] v f)
    (h' : ∀ h f, SmoothPair f → D.spectral h =ᵐ[volume] f → T' h =ᵐ[P.volumeOn B] v f) :
    T = T' := by
  refine DFunLike.coe_injective (Continuous.ext_on D.core_dense T.continuous T'.continuous ?_)
  rintro k ⟨f,hf,he⟩
  exact Lp.ext ((h k f hf he).trans (h' k f hf he).symm)

theorem narrow_core (hr : B ⊆ B') {T : X →L[ℝ] Lp ℂ 2 (P.volumeOn B')}
    {v : (Space → ℂ × ℂ) → Point 3 → ℂ}
    (h : ∀ h f, SmoothPair f → D.spectral h =ᵐ[volume] f → T h =ᵐ[P.volumeOn B'] v f)
    (k : X) (f : Space → ℂ × ℂ) (hf : SmoothPair f) (he : D.spectral k =ᵐ[volume] f) :
    (P.narrow hr).comp T k =ᵐ[P.volumeOn B] v f :=
  (P.narrow_ae hr (T k)).trans ((Measure.absolutelyContinuous_of_le (P.volumeOn_mono hr)).ae_le
    (h k f hf he))

variable (hB : IsCompact B) (hs : B ⊆ strip 0 S)

/-- The map `h ↦ e_iPh` on a compact set. -/
def firstOn (i : Fin 3) : X →L[ℝ] Lp ℂ 2 (P.volumeOn B) :=
  (P.narrow (exists_cylinder hB hs).choose_spec).comp (D.first _ i)

/-- The map `h ↦ e_ie_kPh` on a compact set. -/
def secondOn (i k : Fin 3) : X →L[ℝ] Lp ℂ 2 (P.volumeOn B) :=
  (P.narrow (exists_cylinder hB hs).choose_spec).comp (D.second _ i k)

theorem firstOn_core (i : Fin 3) (h : X) (f : Space → ℂ × ℂ) (hf : SmoothPair f)
    (he : D.spectral h =ᵐ[volume] f) : D.firstOn hB hs i h =ᵐ[P.volumeOn B] P.d i (P.atom D.R f) :=
  D.narrow_core (v := fun f => P.d i (P.atom D.R f)) (exists_cylinder hB hs).choose_spec
    (D.first_core _ i) h f hf he

theorem secondOn_core (i k : Fin 3) (h : X) (f : Space → ℂ × ℂ) (hf : SmoothPair f)
    (he : D.spectral h =ᵐ[volume] f) :
    D.secondOn hB hs i k h =ᵐ[P.volumeOn B] P.d i (P.d k (P.atom D.R f)) :=
  D.narrow_core (v := fun f => P.d i (P.d k (P.atom D.R f))) (exists_cylinder hB hs).choose_spec
    (D.second_core _ i k) h f hf he

include hB hs in
/-- On each compact set there is exactly one bounded extension of the core derivatives. -/
theorem existsUnique_local (i k : Fin 3) :
    (∃! T : X →L[ℝ] Lp ℂ 2 (P.volumeOn B), ∀ h f, SmoothPair f → D.spectral h =ᵐ[volume] f →
      T h =ᵐ[P.volumeOn B] P.d i (P.atom D.R f)) ∧
    ∃! T : X →L[ℝ] Lp ℂ 2 (P.volumeOn B), ∀ h f, SmoothPair f → D.spectral h =ᵐ[volume] f →
      T h =ᵐ[P.volumeOn B] P.d i (P.d k (P.atom D.R f)) :=
  ⟨⟨D.firstOn hB hs i,D.firstOn_core hB hs i,fun _ hT =>
      D.ext_core (fun f => P.d i (P.atom D.R f)) hT (D.firstOn_core hB hs i)⟩,
    ⟨D.secondOn hB hs i k,D.secondOn_core hB hs i k,fun _ hT =>
      D.ext_core (fun f => P.d i (P.d k (P.atom D.R f))) hT (D.secondOn_core hB hs i k)⟩⟩

/-- The local maps are compatible with restriction. -/
theorem restrict_local (hB' : IsCompact B') (hs' : B' ⊆ strip 0 S) (hr : B ⊆ B') (i k : Fin 3) :
    (P.narrow hr).comp (D.firstOn hB' hs' i) = D.firstOn hB hs i ∧
      (P.narrow hr).comp (D.secondOn hB' hs' i k) = D.secondOn hB hs i k :=
  ⟨D.ext_core (fun f => P.d i (P.atom D.R f)) (D.narrow_core hr (D.firstOn_core hB' hs' i))
      (D.firstOn_core hB hs i),
    D.ext_core (fun f => P.d i (P.d k (P.atom D.R f)))
      (D.narrow_core hr (D.secondOn_core hB' hs' i k)) (D.secondOn_core hB hs i k)⟩

/-- On the cylinders these are the given maps. -/
theorem local_cylinder (L : ℝ) (i k : Fin 3) :
    D.firstOn (Impulse.cylinder_compact S L) (cylinder_strip L) i = D.first L i ∧
      D.secondOn (Impulse.cylinder_compact S L) (cylinder_strip L) i k = D.second L i k :=
  ⟨D.ext_core (fun f => P.d i (P.atom D.R f)) (D.firstOn_core _ _ i) (D.first_core L i),
    D.ext_core (fun f => P.d i (P.d k (P.atom D.R f))) (D.secondOn_core _ _ i k)
      (D.second_core L i k)⟩

theorem first_mono {L L' : ℝ} (hL : L ≤ L') (i : Fin 3) (h : X) :
    D.first L' i h =ᵐ[P.volumeOn (Impulse.cylinder S L)] D.first L i h := by
  have he : (P.narrow (cylinder_mono hL)).comp (D.first L' i) = D.first L i :=
    D.ext_core (fun f => P.d i (P.atom D.R f)) (D.narrow_core _ (D.first_core L' i))
      (D.first_core L i)
  rw [← he]
  exact (P.narrow_ae (cylinder_mono hL) _).symm

theorem second_mono {L L' : ℝ} (hL : L ≤ L') (i k : Fin 3) (h : X) :
    D.second L' i k h =ᵐ[P.volumeOn (Impulse.cylinder S L)] D.second L i k h := by
  have he : (P.narrow (cylinder_mono hL)).comp (D.second L' i k) = D.second L i k :=
    D.ext_core (fun f => P.d i (P.d k (P.atom D.R f))) (D.narrow_core _ (D.second_core L' i k))
      (D.second_core L i k)
  rw [← he]
  exact (P.narrow_ae (cylinder_mono hL) _).symm

/-- The field `e_iPh` on the closed slab. -/
def dP (i : Fin 3) (h : X) : Point 3 → ℂ := P.paste fun L => D.first L i h

/-- The field `e_ie_kPh` on the closed slab. -/
def d₂P (i k : Fin 3) (h : X) : Point 3 → ℂ := P.paste fun L => D.second L i k h

/-- The fields have the classes of the local maps on every cylinder. -/
theorem dP_ae (L : ℝ) (i k : Fin 3) (h : X) :
    D.dP i h =ᵐ[P.volumeOn (Impulse.cylinder S L)] D.first L i h ∧
      D.d₂P i k h =ᵐ[P.volumeOn (Impulse.cylinder S L)] D.second L i k h :=
  ⟨P.paste_ae (fun hL => D.first_mono hL i h) L,P.paste_ae (fun hL => D.second_mono hL i k h) L⟩

/-- On the core the fields are the classical frame derivatives. -/
theorem dP_core (i k : Fin 3) (h : X) (f : Space → ℂ × ℂ) (hf : SmoothPair f)
    (he : D.spectral h =ᵐ[volume] f) : D.dP i h =ᵐ[P.vol] P.d i (P.atom D.R f) ∧
      D.d₂P i k h =ᵐ[P.vol] P.d i (P.d k (P.atom D.R f)) :=
  ⟨P.ae_vol fun n => (D.dP_ae n i k h).1.trans (D.first_core n i h f hf he),
    P.ae_vol fun n => (D.dP_ae n i k h).2.trans (D.second_core n i k h f hf he)⟩

end AtomData

end Curvature.ProductSlab.FixedPhase
