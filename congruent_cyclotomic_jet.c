#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    int64_t real;
    int64_t imag;
} Gaussian;

static int64_t residue(int64_t value, int64_t modulus) {
    int64_t result = value % modulus;
    return result < 0 ? result + modulus : result;
}

static int64_t floor_divide(int64_t numerator, int64_t denominator) {
    int64_t quotient = numerator / denominator;
    return numerator % denominator < 0 ? quotient - 1 : quotient;
}

static Gaussian cusp_pair(int64_t numerator, int64_t denominator) {
    int64_t turn = floor_divide(2 * numerator + denominator, 2 * denominator);
    int64_t remainder = numerator - turn * denominator;
    Gaussian value = {1, 0};
    if (2 * remainder == -denominator) {
        value.imag = -1;
    } else if (remainder != 0) {
        Gaussian inverse = cusp_pair(remainder < 0 ? denominator : -denominator,
                                     2 * llabs(remainder));
        value.real -= inverse.real;
        value.imag = -inverse.imag;
    }
    switch (residue(turn, 4)) {
        case 1: return (Gaussian){-value.imag, value.real};
        case 2: return (Gaussian){-value.real, -value.imag};
        case 3: return (Gaussian){value.imag, -value.real};
        default: return value;
    }
}

static int64_t power_mod(int64_t base, int64_t exponent, int64_t modulus) {
    int64_t result = 1;
    for (base = residue(base, modulus); exponent; exponent /= 2) {
        if (exponent % 2) {
            result = result * base % modulus;
        }
        base = base * base % modulus;
    }
    return result;
}

static int is_prime(int64_t number) {
    if (number < 2) {
        return 0;
    }
    for (int64_t factor = 2; factor * factor <= number; ++factor) {
        if (number % factor == 0) {
            return 0;
        }
    }
    return 1;
}

static int fill_twist_character(int64_t d, int8_t *character) {
    int64_t unfactored = d;
    for (int64_t b = 0; b < d; ++b) {
        character[b] = 1;
    }
    for (int64_t q = 3; q <= unfactored; q += 2) {
        if (unfactored % q != 0) {
            continue;
        }
        unfactored /= q;
        if (unfactored % q == 0) {
            return 0;
        }
        int8_t *legendre = malloc((size_t)q);
        if (!legendre) {
            return 0;
        }
        legendre[0] = 0;
        for (int64_t a = 1; a < q; ++a) {
            legendre[a] = -1;
        }
        for (int64_t a = 1; a <= q / 2; ++a) {
            legendre[a * a % q] = 1;
        }
        for (int64_t b = 0; b < d; ++b) {
            character[b] *= legendre[b % q];
        }
        free(legendre);
    }
    return 1;
}

/* The symbols use the base primitive at 0 as unit and omit the common Gauss sum. */
static int64_t positive_twist_symbol(int64_t a, int64_t denominator, int64_t d,
                                     const int8_t *character) {
    int64_t result = 0;
    for (int64_t b = 0; b < d; ++b) {
        if (character[b] != 0) {
            Gaussian value = cusp_pair(4 * (a * d + b * denominator), d * denominator);
            result += character[b] * (d % 4 == 1 ? value.real : value.imag);
        }
    }
    return result;
}

static int64_t frobenius_trace(int64_t d, int64_t p) {
    int64_t sum = 0;
    for (int64_t x = 0; x < p; ++x) {
        int64_t sign = power_mod(x * (x * x - (d % p) * (d % p)), (p - 1) / 2, p);
        sum += sign == p - 1 ? -1 : sign;
    }
    return -sum;
}

static void print_vector(const char *label, const int64_t *entries, int64_t count) {
    printf("%s", label);
    for (int64_t i = 0; i < count; ++i) {
        printf(" %lld", (long long)entries[i]);
    }
    puts("");
}

static int64_t raw_modulus(int64_t p, int64_t depth) {
    int64_t modulus = p;
    for (int64_t layer = 0; layer < depth; ++layer) {
        if (modulus > INT32_MAX / p) {
            return 0;
        }
        modulus *= p;
    }
    return modulus;
}

static int64_t *wild_exponents(int64_t p, int64_t modulus) {
    int64_t *exponents = calloc((size_t)modulus, sizeof(*exponents));
    if (!exponents) {
        return NULL;
    }
    // Raising to p-1 removes the tame part and retains the exponent of 1+p.
    int64_t generator = power_mod(1 + p, p - 1, modulus);
    int64_t power = 1;
    for (int64_t t = 0; t < modulus / p; ++t) {
        exponents[power] = t;
        power = power * generator % modulus;
    }
    return exponents;
}

static int print_raw_packet(int64_t d, int64_t p, int64_t depth, int quadratic,
                            const int8_t *character) {
    int64_t modulus = raw_modulus(p, depth);
    if (!modulus) {
        fputs("raw packet conductor would overflow the modular arithmetic\n", stderr);
        return EXIT_FAILURE;
    }
    int64_t order = modulus / p;
    int64_t *exponents = wild_exponents(p, modulus);
    int64_t *buckets = calloc((size_t)order, sizeof(*buckets));
    if (!exponents || !buckets) {
        free(exponents);
        free(buckets);
        return EXIT_FAILURE;
    }
    for (int64_t a = 1; a < modulus; ++a) {
        if (a % p != 0) {
            int64_t t = exponents[power_mod(a, p - 1, modulus)];
            int64_t weight = quadratic && power_mod(a, (p - 1) / 2, p) != 1 ? -1 : 1;
            buckets[t] += weight * positive_twist_symbol(a, modulus, d, character);
        }
    }
    printf("d=%lld p=%lld a_p=%lld depth=%lld conductor=%lld\n",
           (long long)d, (long long)p, (long long)frobenius_trace(d, p),
           (long long)depth, (long long)modulus);
    print_vector("raw buckets:", buckets, order);
    free(exponents);
    free(buckets);
    return EXIT_SUCCESS;
}

static int print_tame_coefficient(int64_t d, int64_t p, int64_t depth, int64_t ell,
                                  int64_t degree, const int8_t *character) {
    int64_t modulus = raw_modulus(p, depth);
    if (!modulus || modulus > INT32_MAX / ell) {
        fputs("mixed packet conductor would overflow the modular arithmetic\n", stderr);
        return EXIT_FAILURE;
    }
    int64_t previous_order = modulus / (p * p);
    int64_t cyclotomic_degree = (p - 1) * previous_order;
    if (degree < 0 || degree >= cyclotomic_degree) {
        fputs("coefficient must be in the power basis for the primitive wild quotient\n", stderr);
        return EXIT_FAILURE;
    }
    int64_t tame_order = 1;
    for (int64_t factor = ell - 1; factor % p == 0; factor /= p) {
        tame_order *= p;
    }
    int64_t tame_labels[997] = {0};
    int64_t buckets[997] = {0};
    int64_t generator = 1;
    while (power_mod(generator, (ell - 1) / p, ell) == 1) {
        ++generator;
    }
    int64_t tame_generator = power_mod(generator, (ell - 1) / tame_order, ell);
    int64_t power = 1;
    for (int64_t t = 0; t < tame_order; ++t) {
        tame_labels[power] = t;
        power = power * tame_generator % ell;
    }
    int64_t *exponents = wild_exponents(p, modulus);
    if (!exponents) {
        return EXIT_FAILURE;
    }
    // X^((p-1)*previous_order) reduces to minus the earlier equally spaced powers.
    int64_t subtract_degree = cyclotomic_degree + degree % previous_order;
    int64_t conductor = modulus * ell;
    for (int64_t a = 1; a < conductor; ++a) {
        if (a % p == 0 || a % ell == 0) {
            continue;
        }
        int64_t t = exponents[power_mod(a, p - 1, modulus)];
        if (t == degree || t == subtract_degree) {
            int64_t label = tame_labels[power_mod(a, (ell - 1) / tame_order, ell)];
            int64_t symbol = positive_twist_symbol(a, conductor, d, character);
            buckets[label] += t == degree ? symbol : -symbol;
        }
    }
    printf("d=%lld p=%lld depth=%lld ell=%lld conductor=%lld tame_order=%lld coefficient=%lld\n",
           (long long)d, (long long)p, (long long)depth, (long long)ell,
           (long long)conductor, (long long)tame_order, (long long)degree);
    print_vector("tame buckets:", buckets, tame_order);
    free(exponents);
    return EXIT_SUCCESS;
}

int main(int argc, char **argv) {
    if (argc != 3 && argc != 4 && argc != 5 && argc != 6) {
        fprintf(stderr, "usage: %s d p [raw-depth [quadratic | tame-prime coefficient]]\n", argv[0]);
        return EXIT_FAILURE;
    }
    int64_t d = strtoll(argv[1], NULL, 10);
    int64_t p = strtoll(argv[2], NULL, 10);
    int64_t depth = argc >= 4 ? strtoll(argv[3], NULL, 10) : 0;
    if (d < 1 || d > 1000000 || d % 2 == 0 || p > 997 || p < 3 ||
        (argc == 3 && p % 4 != 1) || depth < 0 ||
        !is_prime(p) || (argc != 4 && d % p == 0)) {
        fputs("expected odd squarefree d <= 1000000 and odd p <= 997 (good unless using raw depth)\n",
              stderr);
        return EXIT_FAILURE;
    }
    if (argc == 5 && (strcmp(argv[4], "quadratic") != 0 || p % 4 != 1)) {
        fputs("expected quadratic at an odd prime with even quadratic character\n", stderr);
        return EXIT_FAILURE;
    }
    int8_t *character = malloc((size_t)d);
    if (!character || !fill_twist_character(d, character)) {
        free(character);
        fputs("could not construct the squarefree twist character\n", stderr);
        return EXIT_FAILURE;
    }
    if (argc == 6) {
        int64_t ell = strtoll(argv[4], NULL, 10);
        if (depth < 1 || ell <= p || ell > 997 || !is_prime(ell) || d % ell == 0 ||
            (ell - 1) % p != 0) {
            fputs("expected a positive wild depth and a good tame prime ell with p | ell-1\n", stderr);
            free(character);
            return EXIT_FAILURE;
        }
        int64_t degree = strtoll(argv[5], NULL, 10);
        int result = print_tame_coefficient(d, p, depth, ell, degree, character);
        free(character);
        return result;
    }
    if (argc == 4 || argc == 5) {
        int result = print_raw_packet(d, p, depth, argc == 5, character);
        free(character);
        return result;
    }
    int64_t *buckets = calloc((size_t)p, sizeof(*buckets));
    int64_t *jets = calloc((size_t)p, sizeof(*jets));
    if (!buckets || !jets) {
        free(character);
        free(buckets);
        free(jets);
        fputs("could not allocate the ordinary packet\n", stderr);
        return EXIT_FAILURE;
    }
    int64_t level_p_mass = 0;
    for (int64_t a = 1; a < p; ++a) {
        level_p_mass += positive_twist_symbol(a, p, d, character);
    }
    int64_t p_squared = p * p;
    for (int64_t a = 1; a < p_squared; ++a) {
        if (a % p != 0) {
            // The class is (1+p)^t after quotienting by the Teichmuller units.
            int64_t t = residue(-(power_mod(a, p - 1, p_squared) - 1) / p, p);
            buckets[t] += positive_twist_symbol(a, p_squared, d, character);
        }
    }
    int64_t a_p = frobenius_trace(d, p);
    if (a_p == 0) {
        fputs("prime is not ordinary\n", stderr);
        return EXIT_FAILURE;
    }
    int64_t alpha_inverse = power_mod(a_p, p - 2, p);
    for (int64_t t = 0; t < p; ++t) {
        int64_t term = residue(buckets[t] - alpha_inverse * level_p_mass, p);
        int64_t choose = 1;
        for (int64_t j = 0; j <= t; ++j) {
            jets[j] = residue(jets[j] + term * choose, p);
            choose = residue(choose * (t - j) * power_mod(j + 1, p - 2, p), p);
        }
    }
    printf("d=%lld p=%lld a_p=%lld level_p_mass=%lld central_symbol=%lld\n",
           (long long)d, (long long)p, (long long)a_p, (long long)level_p_mass,
           (long long)positive_twist_symbol(0, 1, d, character));
    print_vector("raw buckets:", buckets, p);
    print_vector("stabilized jets modulo p, up to alpha^-2:", jets, p);
    free(character);
    free(buckets);
    free(jets);
    return EXIT_SUCCESS;
}
